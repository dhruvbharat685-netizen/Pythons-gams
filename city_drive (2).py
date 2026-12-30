#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
CITY DRIVE 3D  -  racing / driving game with 5 game modes, 50 story levels,
procedural engine sounds, particle effects.   Pygame + PyOpenGL.

Run it with:     python city_drive.py

MODES (main menu)
    STORY MODE      50 levels, easy -> hard (races, traffic runs, drag races, coins, drifting)
    TRAFFIC RACING  endless highway, overtake traffic, near-misses = bonus points
    CITY MODE       checkpoint challenge through the city against the clock
    DRAG RACE       400 m strip, launch control + gear shifting, beat the rival
    MOUNTAIN ROAD   endless hill road: straights, curves, sharp turns, potholes, gravel, rocks, traffic
    HILL RACE       gate-to-gate time race on the mountain road
    HILL CLIMB      reach the summit (3 km) before the clock runs out
    OPEN WORLD      huge free-roam city with traffic and coins
    GARAGE          pick CAR / BIKE / TRUCK / AIRPLANE (7 of each) + colour (R = rev, H = horn)

DRIVING
    W / Up        accelerate            S / Down    brake / reverse
    A D / arrows  steer                 Space       handbrake (drift!)
    Left Shift    nitro boost           H           horn
    C             change camera         R           put the car back on the road
    E / Q         shift up / down (drag race manual mode, T toggles auto/manual)
    Y             headlights auto / on / off
    ROAD TRIP     rivals, stars, unlockable landscapes, daily challenge, best-time ghost; MONSTER STUNTS: ramps and flips
    MONSTER RAMPAGE  drive a monster truck over cars, bikes and trucks (Monster Crusher / Titan Beast)
    B             drift mode on / off (slippery rear wheels, smoke and skid marks)
    P / Esc       pause menu            M           mute / unmute

AIRPLANES (garage -> AIRPLANE; best in OPEN WORLD)
    W / S         throttle up / down    A D / arrows   bank and turn
    Down arrow    nose UP (climb)       Up arrow       nose DOWN (dive)
    Space         brakes                Left Shift     afterburner / boost
    Take off: full throttle, wait for take-off speed, then hold the DOWN arrow.
"""
import array
import bisect
import datetime
import json
import math
import os
import random

import pygame
import OpenGL
OpenGL.ERROR_CHECKING = False    # workaround: do not crash on OpenGL errors (set before importing GL)
from OpenGL.GL import *
from OpenGL.GLU import *

# =============================================================================
#  SETTINGS  (feel free to change these)
# =============================================================================
WIN_W, WIN_H = 1280, 720      # window size (the window can be resized)
FPS_LIMIT = 60
MSAA = 4                      # anti-aliasing samples (0 = off)
SEED = 12                     # change it to get a different city
CITY_GRID = 10                # city modes: 10 x 10 blocks (about 760 m wide)
OPEN_GRID = 22                # open world: 22 x 22 blocks (about 1.7 km wide)
TRAFFIC_SIDE = 1              # 1 = drive on the right, -1 = drive on the left (India); chosen on the setup screen


def set_traffic_side(i):
    """0 = right-hand traffic (drive on the right), 1 = left-hand traffic (drive on the left)."""
    global TRAFFIC_SIDE
    TRAFFIC_SIDE = 1 if i == 0 else -1
DRAW_BLOCKS = 7               # how many city blocks are drawn around you (lower = faster)

BLOCK = 58.0                  # size of one city block
ROAD = 18.0                   # road width (2 lanes each way)
SIDEWALK = 4.0
CURB = 0.25                   # sidewalk height

# ---- derived values (don't touch) ----
PITCH = BLOCK + ROAD
HALF_ROAD = ROAD / 2.0
CELL = 16.0
DIRS = ((1, 0), (-1, 0), (0, 1), (0, -1))
LANE_OFFSETS = (2.25, 6.75)

SKY_TOP = (0.20, 0.44, 0.86)
SKY_HORIZON = (0.74, 0.85, 0.95)

# ---- round 2: environment (time of day + rain), upgrades, tuning --------------------------
ENV = {"tod": 0.45, "rain": 0.0, "mode": "auto", "wet": False, "rain_t": 50.0, "target": 0.0, "snow": 0.0, "fog": 0.0, "ice": False}
UPG = {}                      # str(vehicle index) -> [engine, tyres, nitro]  (each 0..3)
_TUNED = {}
TIPS = [
    "TIP: Hold SPACE (hand-brake) to drift round corners.",
    "TIP: Near-misses in traffic build your combo.",
    "TIP: Win races to earn coins, then unlock new vehicles in the GARAGE.",
    "TIP: Press 1, 2 or 3 in the garage to upgrade engine, tyres and nitro.",
    "TIP: Planes need speed to take off - hold W, then pull the nose up.",
    "TIP: F2 changes the weather, F3 skips time of day.",
    "TIP: Rain makes the road slippery - brake early!",
    "TIP: Press C to change camera angle.",
    "TIP: On the MOUNTAIN ROAD, slow down for potholes and gravel - and watch the climbs!",
]
_STARS = None
SETTINGS = {"vol": 9, "lines": 1, "minimap": 1, "police": 1, "tflow": 1, "split": 0, "scen": 0, "ask": 1, "style": 0, "side": 0}   # split: 0 = side by side, 1 = stacked
HEADLIGHT = {"on": False, "pos": (0.0, 0.0, 0.0), "dir": (0.0, 0.0, 1.0)}
WEATHER_MODES = ("auto", "clear", "rain", "snow", "fog")
WEATHER_NAMES = {"auto": "AUTOMATIC", "clear": "CLEAR", "rain": "RAIN", "snow": "SNOW", "fog": "FOG"}
WEATHER_SET_NAMES = {"auto": "AUTOMATIC", "clear": "ALWAYS CLEAR", "rain": "ALWAYS RAINY", "snow": "ALWAYS SNOWY", "fog": "ALWAYS FOGGY"}
TIME_NAMES = ("KEEP CURRENT", "MORNING", "NOON", "EVENING", "NIGHT")
TIME_MARKS = (None, 0.30, 0.50, 0.74, 0.95)
TFLOW = (0.0, 1.0, 4.0)
TFLOW_NAMES = ("OFF", "NORMAL", "FAST")
POLICE_NAMES = ("EASY", "NORMAL", "HARD")
POLICE_SPEED = (26.0, 31.0, 36.0)


def _lerp(a, b, k):
    return a + (b - a) * k


def _lerp3(a, b, k):
    return (_lerp(a[0], b[0], k), _lerp(a[1], b[1], k), _lerp(a[2], b[2], k))


_SKY_KEYS = [
    (0.00, (0.03, 0.04, 0.12), (0.08, 0.09, 0.20)),
    (0.20, (0.06, 0.08, 0.24), (0.30, 0.22, 0.34)),
    (0.27, (0.22, 0.34, 0.62), (0.96, 0.62, 0.40)),
    (0.35, (0.20, 0.44, 0.86), (0.74, 0.85, 0.95)),
    (0.65, (0.20, 0.44, 0.86), (0.74, 0.85, 0.95)),
    (0.73, (0.20, 0.28, 0.58), (0.98, 0.56, 0.30)),
    (0.80, (0.07, 0.08, 0.26), (0.32, 0.20, 0.34)),
    (0.90, (0.03, 0.04, 0.12), (0.08, 0.09, 0.20)),
    (1.00, (0.03, 0.04, 0.12), (0.08, 0.09, 0.20)),
]


def daylight(tod=None):
    """0 = deep night, 1 = full day."""
    t = ENV["tod"] if tod is None else tod
    return clamp(math.sin(2 * math.pi * (t - 0.25)) * 1.5 + 0.3, 0.0, 1.0)


def env_sky():
    t = ENV["tod"] % 1.0
    for i in range(len(_SKY_KEYS) - 1):
        a, b = _SKY_KEYS[i], _SKY_KEYS[i + 1]
        if a[0] <= t <= b[0]:
            k = (t - a[0]) / max(1e-6, b[0] - a[0])
            top, hor = _lerp3(a[1], b[1], k), _lerp3(a[2], b[2], k)
            break
    else:
        top, hor = _SKY_KEYS[0][1], _SKY_KEYS[0][2]
    r = max(ENV["rain"], ENV["snow"] * 0.9, ENV["fog"] * 0.9)
    if r > 0.01:
        dl = 0.25 + 0.75 * daylight()
        grey = (0.46 * dl, 0.49 * dl, 0.53 * dl)
        top = _lerp3(top, grey, 0.75 * r)
        hor = _lerp3(hor, (grey[0] * 1.15, grey[1] * 1.15, grey[2] * 1.15), 0.8 * r)
    return top, hor


def env_ambient():
    dl = daylight()
    k = (0.30 + 0.70 * dl) * (1.0 - 0.25 * ENV["rain"])
    mo = 0.14 * (1.0 - dl)                                       # moonlight: walls must not vanish at night
    return (0.28 * k + 0.02 + 0.85 * mo, 0.30 * k + 0.02 + 0.90 * mo, 0.34 * k + 0.06 + 1.15 * mo, 1.0)


def apply_env(indoor=False):
    """Set clear colour, fog and sun light for the current time / weather."""
    if indoor:
        glClearColor(SKY_HORIZON[0], SKY_HORIZON[1], SKY_HORIZON[2], 1.0)
        glFogfv(GL_FOG_COLOR, (SKY_HORIZON[0], SKY_HORIZON[1], SKY_HORIZON[2], 1.0))
        glFogf(GL_FOG_START, 150.0)
        glFogf(GL_FOG_END, 560.0)
        glLightfv(GL_LIGHT0, GL_DIFFUSE, (0.95, 0.92, 0.82, 1.0))
        glLightfv(GL_LIGHT0, GL_SPECULAR, (1.0, 0.97, 0.90, 1.0))
        glLightfv(GL_LIGHT0, GL_AMBIENT, (0.15, 0.15, 0.17, 1.0))
        glDisable(GL_LIGHT2)
        return
    top, hor = env_sky()
    glClearColor(hor[0], hor[1], hor[2], 1.0)
    glFogfv(GL_FOG_COLOR, (hor[0], hor[1], hor[2], 1.0))
    r = max(ENV["rain"], ENV["snow"] * 0.8)
    fg = ENV["fog"]
    glFogf(GL_FOG_START, _lerp(_lerp(150.0, 40.0, r), 4.0, fg))
    glFogf(GL_FOG_END, _lerp(_lerp(560.0, 300.0, r), 130.0, fg))
    dl = daylight()
    sun = (0.18 + 0.82 * dl) * (1.0 - 0.45 * r)
    warm = 1.0 - clamp(abs(ENV["tod"] - 0.5) / 0.25, 0.0, 1.0) ** 3 * 0.0
    glLightfv(GL_LIGHT0, GL_DIFFUSE, (0.95 * sun, 0.92 * sun * (0.85 + 0.15 * dl), 0.82 * sun * (0.7 + 0.3 * dl), 1.0))
    glLightfv(GL_LIGHT0, GL_SPECULAR, (sun, 0.97 * sun, 0.90 * sun, 1.0))
    glLightfv(GL_LIGHT0, GL_AMBIENT, (0.15 * sun, 0.15 * sun, 0.17 * sun + 0.02, 1.0))
    nt = 1.0 - dl                                                # cool moon fill light from the opposite side
    glLightfv(GL_LIGHT1, GL_DIFFUSE, (0.28 + 0.30 * nt, 0.32 + 0.32 * nt, 0.42 + 0.36 * nt, 1.0))


def tuned_model(mi, wet=None, tier=0):
    """Vehicle physics dict with upgrades, wet-road grip and damage applied."""
    lv = UPG.get(str(mi)) or (0, 0, 0)
    ice = ENV["ice"] if wet is None else False
    wet = ENV["wet"] if wet is None else wet
    key = (mi, tuple(lv), bool(wet), tier, bool(ice))
    m = _TUNED.get(key)
    if m is None:
        b = VEHICLES[mi]
        m = dict(b)
        e, t, n = lv
        m["vmax"] = b["vmax"] * (1.0 + 0.04 * e)
        m["accel"] = b["accel"] * (1.0 + 0.07 * e)
        m["grip"] = b["grip"] * (1.0 + 0.05 * t)
        m["brake"] = b["brake"] * (1.0 + 0.06 * t)
        m["nzl"] = n
        if tier:
            m["vmax"] *= 1.0 - 0.05 * tier
            m["accel"] *= 1.0 - 0.08 * tier
            m["steer"] *= 1.0 - 0.04 * tier
        if wet and b["cat"] != "plane":
            m["grip"] *= 0.86
            m["brake"] *= 0.90
        if ice and b["cat"] != "plane":                      # snow: icy road
            m["grip"] *= 0.80
            m["brake"] *= 0.82
        _TUNED[key] = m
    return m


def dmg_color(col, d):
    if d < 0.05:
        return col
    k = 1.0 - 0.45 * d
    return (col[0] * k, col[1] * k, col[2] * k)


def veh_price(mi):
    rank = CAT_INDEX[VEHICLES[mi]["cat"]].index(mi)
    return (0, 250, 500, 900, 1500, 2400, 3600, 5000)[rank]


def upg_cost(mi, lvl):
    rank = CAT_INDEX[VEHICLES[mi]["cat"]].index(mi)
    return (100 + 40 * rank) * (lvl + 1)


def get_stars():
    global _STARS
    if _STARS is None:
        r = random.Random(77)
        _STARS = [(r.random(), r.random() ** 1.5 * 0.52, r.random()) for _ in range(140)]
    return _STARS
SAVE_PATH = os.path.join(os.path.expanduser("~"), ".city_drive_3d_save.json")

# =============================================================================
#  CAR DATA
# =============================================================================
COLORS = [
    ("Racing Red", (0.85, 0.05, 0.07)),
    ("Sun Yellow", (0.98, 0.80, 0.05)),
    ("Sky Blue", (0.10, 0.45, 0.95)),
    ("Lime Green", (0.35, 0.80, 0.10)),
    ("Midnight Black", (0.06, 0.06, 0.07)),
    ("Pearl White", (0.93, 0.93, 0.95)),
    ("Sunset Orange", (1.00, 0.42, 0.05)),
    ("Hot Pink", (1.00, 0.20, 0.60)),
    ("Royal Purple", (0.45, 0.15, 0.75)),
    ("Gunmetal", (0.35, 0.37, 0.42)),
    ("Teal", (0.00, 0.60, 0.60)),
    ("Gold", (0.85, 0.65, 0.15)),
]

# Body measurements: L length, W width, yb bottom, hn nose height, hb belt height,
# ht tail height, hr roof height.  wsb/wst/rrt/rwb are distances measured from the
# FRONT of the car to: windshield base, roof front, roof rear, rear-window base.
CAR_MODELS = [
    dict(name="Rosso GT", L=4.6, W=1.95, yb=0.17, hn=0.56, hb=0.80, ht=0.86, hr=1.20,
         wsb=1.70, wst=2.50, rrt=3.40, rwb=4.05, wr=0.35, ww=0.28, wb=2.70,
         vmax=62, accel=13.0, grip=7.5, steer=1.00, brake=28, color=0, wing=True),
    dict(name="Veloce X", L=4.8, W=2.08, yb=0.14, hn=0.42, hb=0.70, ht=0.80, hr=1.08,
         wsb=2.00, wst=2.85, rrt=3.55, rwb=4.15, wr=0.36, ww=0.34, wb=2.75,
         vmax=72, accel=15.5, grip=8.0, steer=0.95, brake=32, color=1, wing=True),
    dict(name="Urban SUV", L=4.9, W=2.00, yb=0.32, hn=0.95, hb=1.18, ht=1.20, hr=1.78,
         wsb=1.35, wst=2.05, rrt=4.15, rwb=4.72, wr=0.43, ww=0.30, wb=2.95,
         vmax=46, accel=9.5, grip=6.5, steer=0.85, brake=22, color=6, rails=True),
    dict(name="Muscle V8", L=4.9, W=1.98, yb=0.20, hn=0.76, hb=0.96, ht=0.98, hr=1.40,
         wsb=1.95, wst=2.70, rrt=3.60, rwb=4.20, wr=0.38, ww=0.32, wb=2.85,
         vmax=58, accel=14.5, grip=5.5, steer=0.95, brake=26, color=4, scoop=True),
    dict(name="Street Hatch", L=3.95, W=1.78, yb=0.22, hn=0.72, hb=0.92, ht=0.98, hr=1.50,
         wsb=1.15, wst=1.85, rrt=3.30, rwb=3.75, wr=0.31, ww=0.22, wb=2.40,
         vmax=44, accel=10.0, grip=8.5, steer=1.15, brake=24, color=2),
    dict(name="Hyper Concept", L=4.7, W=2.00, yb=0.13, hn=0.45, hb=0.72, ht=0.72, hr=1.02,
         wsb=1.90, wst=2.75, rrt=3.40, rwb=4.00, wr=0.35, ww=0.30, wb=2.70,
         vmax=78, accel=17.0, grip=8.5, steer=1.00, brake=34, color=3, wing=True,
         glow=(0.0, 0.9, 1.0)),
    dict(name="Spyder Roadster", L=4.5, W=1.96, yb=0.16, hn=0.50, hb=0.78, ht=0.82, hr=1.10,
         wsb=1.75, wst=2.30, rrt=3.40, rwb=4.00, wr=0.35, ww=0.28, wb=2.65,
         vmax=66, accel=14.0, grip=7.2, steer=1.00, brake=29, color=5, open=True),
]


# Engine / sound personality of every car (same order as CAR_MODELS).
#   idle / red : idle and redline rpm      gears : number of gears (1 = electric)
#   horn       : two horn notes (Hz)       turbo : turbo whistle strength (0 = none)
#   flame      : backfire flames on shifts and lift-off
#   snd        : how the engine sound is synthesised (see synth_piston / synth_electric)
CAR_EXTRA = [
    dict(label="4.0L flat-plane V8", idle=900, red=8200, gears=6, horn=(440, 554), turbo=0.0, flame=True,
         snd=dict(kind="piston", cyl=8, res=420, decay=230, harm=(0.5, 0.3), lope=0.04, noise=0.10, drive=2.2, tick=0.0)),
    dict(label="5.2L screaming V10", idle=1000, red=9000, gears=7, horn=(500, 630), turbo=0.0, flame=True,
         snd=dict(kind="piston", cyl=10, res=700, decay=300, harm=(0.6, 0.45), lope=0.02, noise=0.08, drive=2.6, tick=0.0)),
    dict(label="3.0L turbo diesel V6", idle=700, red=5200, gears=6, horn=(330, 415), turbo=0.45, flame=False,
         snd=dict(kind="piston", cyl=6, res=150, decay=110, harm=(0.35, 0.1), lope=0.10, noise=0.22, drive=1.6, tick=0.5)),
    dict(label="6.2L cross-plane V8", idle=650, red=6200, gears=5, horn=(370, 466), turbo=0.0, flame=True,
         snd=dict(kind="piston", cyl=8, res=110, decay=80, harm=(0.7, 0.5), lope=0.35, noise=0.14, drive=3.0, tick=0.0)),
    dict(label="1.4L turbo inline-4", idle=850, red=6800, gears=6, horn=(480, 600), turbo=0.30, flame=False,
         snd=dict(kind="piston", cyl=4, res=330, decay=250, harm=(0.4, 0.5), lope=0.06, noise=0.16, drive=2.0, tick=0.0)),
    dict(label="Quad-motor electric", idle=0, red=1, gears=1, horn=(620, 780), turbo=0.0, flame=False,
         snd=dict(kind="electric")),
    dict(label="3.8L twin-turbo flat-6", idle=800, red=8000, gears=7, horn=(400, 503), turbo=0.40, flame=True,
         snd=dict(kind="piston", cyl=6, res=260, decay=160, harm=(0.45, 0.25), lope=0.03, noise=0.09, drive=2.3, tick=0.0)),
]
for _m, _e in zip(CAR_MODELS, CAR_EXTRA):
    _m.update(_e)

for _m in CAR_MODELS:
    _m["cat"] = "car"

# =============================================================================
#  THE GARAGE: 4 TYPES x 7 VEHICLES  (cars first, so old car numbers stay valid)
#  Extra keys for the new vehicles:
#    cat   car / bike / truck / plane          cr    collision radius (m)
#    lean  how far a bike leans in corners     ax    truck axles: (z, steered, dual tyres)
#    exx / exy   exhaust position              trk   half track for skid marks / dust
#    vlift  plane: take-off speed (m/s)        L, W  plane: length and WING SPAN
# =============================================================================
BIKE_MODELS = [
    dict(name="Falcon 1000", cat="bike", kind="naked", L=2.10, W=0.75, yb=0.14, hn=0.95, hb=0.88, ht=0.95, hr=1.62,
         wr=0.33, ww=0.17, wb=1.45, vmax=60, accel=15.0, grip=7.4, steer=1.35, brake=26, color=0,
         cr=0.42, exx=0.16, exy=0.36, trk=0.0, lean=0.75, pitch_k=0.5,
         label="1000cc inline-4 naked roadster", idle=1100, red=12000, gears=6, horn=(700, 880), turbo=0.0, flame=True,
         snd=dict(kind="piston", cyl=4, res=520, decay=330, harm=(0.5, 0.45), lope=0.02, noise=0.10, drive=2.2, tick=0.0),
         bk=dict(rf=0.33, rr=0.34, wf=0.15, wr=0.19, fl=0.62, rake=25)),
    dict(name="Viper RR", cat="bike", kind="sport", L=2.05, W=0.72, yb=0.13, hn=0.98, hb=0.86, ht=0.98, hr=1.50,
         wr=0.32, ww=0.19, wb=1.42, vmax=74, accel=17.5, grip=7.8, steer=1.20, brake=30, color=2,
         cr=0.42, exx=0.14, exy=0.34, trk=0.0, lean=0.80, pitch_k=0.5,
         label="1000cc superbike, full fairing", idle=1200, red=14000, gears=6, horn=(760, 950), turbo=0.0, flame=True,
         snd=dict(kind="piston", cyl=4, res=640, decay=380, harm=(0.6, 0.5), lope=0.015, noise=0.08, drive=2.6, tick=0.0),
         bk=dict(rf=0.32, rr=0.33, wf=0.17, wr=0.21, fl=0.58, rake=23.5)),
    dict(name="Iron Outlaw", cat="bike", kind="cruiser", L=2.55, W=0.95, yb=0.15, hn=1.00, hb=0.70, ht=0.80, hr=1.50,
         wr=0.34, ww=0.20, wb=1.85, vmax=46, accel=10.0, grip=6.0, steer=0.95, brake=20, color=4,
         cr=0.48, exx=0.20, exy=0.30, trk=0.0, lean=0.55, pitch_k=0.35,
         label="1800cc V-twin cruiser", idle=750, red=5600, gears=5, horn=(330, 415), turbo=0.0, flame=True,
         snd=dict(kind="piston", cyl=2, res=100, decay=70, harm=(0.8, 0.6), lope=0.45, noise=0.14, drive=3.2, tick=0.0),
         bk=dict(rf=0.33, rr=0.35, wf=0.12, wr=0.27, fl=0.78, rake=33)),
    dict(name="Dune Explorer", cat="bike", kind="adventure", L=2.25, W=0.98, yb=0.26, hn=1.25, hb=1.05, ht=1.15, hr=1.95,
         wr=0.40, ww=0.14, wb=1.60, vmax=48, accel=10.5, grip=6.6, steer=1.10, brake=22, color=6,
         cr=0.50, exx=0.21, exy=0.45, trk=0.0, lean=0.60, pitch_k=0.45,
         label="1200cc twin, long-travel adventure", idle=900, red=9000, gears=6, horn=(420, 520), turbo=0.0, flame=False,
         snd=dict(kind="piston", cyl=2, res=190, decay=140, harm=(0.5, 0.3), lope=0.22, noise=0.12, drive=2.0, tick=0.0),
         bk=dict(rf=0.40, rr=0.38, wf=0.12, wr=0.16, fl=0.90, rake=27)),
    dict(name="Mud Hawk 450", cat="bike", kind="dirt", L=2.15, W=0.80, yb=0.30, hn=1.20, hb=1.00, ht=1.10, hr=1.85,
         wr=0.37, ww=0.10, wb=1.50, vmax=40, accel=12.0, grip=6.2, steer=1.30, brake=20, color=3,
         cr=0.42, exx=0.14, exy=0.55, trk=0.0, lean=0.75, pitch_k=0.7,
         label="450cc single, motocross", idle=1500, red=11000, gears=5, horn=(500, 620), turbo=0.0, flame=False,
         snd=dict(kind="piston", cyl=1, res=380, decay=200, harm=(0.5, 0.3), lope=0.12, noise=0.20, drive=2.4, tick=0.0),
         bk=dict(rf=0.40, rr=0.36, wf=0.095, wr=0.12, fl=0.95, rake=27)),
    dict(name="Zippy 125", cat="bike", kind="scooter", L=1.85, W=0.70, yb=0.12, hn=0.95, hb=0.80, ht=0.85, hr=1.55,
         wr=0.21, ww=0.12, wb=1.28, vmax=28, accel=6.5, grip=7.5, steer=1.40, brake=18, color=7,
         cr=0.40, exx=0.12, exy=0.28, trk=0.0, lean=0.70, pitch_k=0.3,
         label="125cc automatic city scooter", idle=1800, red=7000, gears=1, horn=(820, 1000), turbo=0.0, flame=False,
         snd=dict(kind="piston", cyl=1, res=650, decay=260, harm=(0.4, 0.4), lope=0.05, noise=0.25, drive=2.0, tick=0.0),
         bk=dict(rf=0.21, rr=0.21, wf=0.10, wr=0.13, fl=0.45, rake=26)),
    dict(name="Volt Phantom", cat="bike", kind="electric", L=2.10, W=0.78, yb=0.14, hn=0.92, hb=0.85, ht=0.95, hr=1.58,
         wr=0.32, ww=0.17, wb=1.45, vmax=70, accel=18.5, grip=8.0, steer=1.20, brake=30, color=10,
         cr=0.42, exx=0.0, exy=0.34, trk=0.0, lean=0.80, pitch_k=0.6,
         label="Dual-motor electric hyper-bike", idle=0, red=1, gears=1, horn=(800, 1000), turbo=0.0, flame=False,
         snd=dict(kind="electric"), glow=(0.0, 0.9, 1.0),
         bk=dict(rf=0.32, rr=0.33, wf=0.15, wr=0.20, fl=0.60, rake=24)),
]

TRUCK_MODELS = [
    dict(name="Ranger Pickup", cat="truck", kind="pickup", L=5.40, W=2.05, yb=0.30, hn=1.15, hb=1.35, ht=1.30, hr=2.00,
         wr=0.45, ww=0.32, wb=3.30, vmax=48, accel=9.5, grip=6.4, steer=0.90, brake=22, color=2,
         cr=1.0, exx=0.60, exy=0.42, trk=0.97, ax=[(1.65, True, False), (-1.65, False, False)],
         label="5.7L V8 pickup", idle=700, red=5600, gears=6, horn=(300, 380), turbo=0.0, flame=False,
         snd=dict(kind="piston", cyl=8, res=120, decay=85, harm=(0.7, 0.5), lope=0.30, noise=0.14, drive=2.8, tick=0.0)),
    dict(name="Cargo Hauler", cat="truck", kind="box", L=7.40, W=2.30, yb=0.34, hn=1.30, hb=1.50, ht=1.40, hr=2.55,
         wr=0.50, ww=0.34, wb=4.20, vmax=38, accel=6.2, grip=5.4, steer=0.75, brake=18, color=5,
         cr=1.1, exx=0.70, exy=0.50, trk=1.10, ax=[(2.55, True, False), (-2.30, False, True)],
         label="4.5L turbo-diesel box truck", idle=650, red=4200, gears=5, horn=(280, 350), turbo=0.35, flame=False,
         snd=dict(kind="piston", cyl=4, res=130, decay=100, harm=(0.35, 0.1), lope=0.12, noise=0.24, drive=1.6, tick=0.5)),
    dict(name="Road Titan", cat="truck", kind="semi", L=15.80, W=2.55, yb=0.40, hn=1.80, hb=2.20, ht=2.00, hr=3.60,
         wr=0.52, ww=0.34, wb=6.40, vmax=36, accel=4.8, grip=4.6, steer=0.62, brake=16, color=0,
         cr=1.25, exx=1.05, exy=0.90, trk=1.22,
         ax=[(6.30, True, False), (3.90, False, True), (2.60, False, True), (-5.70, False, True), (-6.95, False, True)],
         label="15L turbo-diesel semi, 18-wheeler", idle=600, red=3000, gears=7, horn=(230, 290), turbo=0.60, flame=False,
         snd=dict(kind="piston", cyl=6, res=90, decay=60, harm=(0.5, 0.2), lope=0.20, noise=0.26, drive=2.2, tick=0.7)),
    dict(name="Quarry King", cat="truck", kind="dump", L=8.80, W=2.65, yb=0.45, hn=1.90, hb=2.10, ht=1.90, hr=3.30,
         wr=0.68, ww=0.45, wb=5.20, vmax=30, accel=5.0, grip=5.0, steer=0.70, brake=16, color=1,
         cr=1.3, exx=0.95, exy=0.90, trk=1.18, ax=[(3.50, True, False), (-1.80, False, True), (-3.20, False, True)],
         label="12L diesel dump truck", idle=650, red=3600, gears=6, horn=(250, 320), turbo=0.40, flame=False,
         snd=dict(kind="piston", cyl=6, res=100, decay=75, harm=(0.45, 0.2), lope=0.18, noise=0.24, drive=2.0, tick=0.6)),
    dict(name="Fuel Tanker", cat="truck", kind="tanker", L=11.20, W=2.50, yb=0.40, hn=1.70, hb=2.00, ht=1.90, hr=3.50,
         wr=0.52, ww=0.34, wb=6.00, vmax=34, accel=4.5, grip=4.4, steer=0.65, brake=15, color=5,
         cr=1.2, exx=1.00, exy=0.85, trk=1.18,
         ax=[(4.45, True, False), (1.40, False, True), (-4.10, False, True), (-5.30, False, True)],
         label="11L turbo-diesel tanker", idle=620, red=3200, gears=6, horn=(240, 300), turbo=0.50, flame=False,
         snd=dict(kind="piston", cyl=6, res=95, decay=65, harm=(0.5, 0.2), lope=0.20, noise=0.25, drive=2.1, tick=0.6)),
    dict(name="Monster Crusher", cat="truck", kind="monster", L=5.00, W=3.30, yb=1.10, hn=2.50, hb=2.60, ht=2.60, hr=3.60,
         wr=1.30, ww=1.05, wb=3.20, vmax=72, accel=16.0, grip=5.6, steer=1.00, brake=28, color=3,
         cr=1.5, exx=0.80, exy=1.30, trk=1.20, ax=[(1.60, True, False), (-1.60, False, False)],
         label="9.0L supercharged V8 monster", idle=800, red=6500, gears=5, horn=(200, 250), turbo=0.0, flame=True,
         snd=dict(kind="piston", cyl=8, res=100, decay=70, harm=(0.8, 0.6), lope=0.40, noise=0.16, drive=3.2, tick=0.0)),
    dict(name="Rescue 7", cat="truck", kind="fire", L=9.20, W=2.55, yb=0.40, hn=1.90, hb=2.20, ht=2.10, hr=3.20,
         wr=0.55, ww=0.36, wb=5.40, vmax=36, accel=7.0, grip=5.5, steer=0.70, brake=20, color=0,
         cr=1.25, exx=1.00, exy=0.80, trk=1.20, ax=[(3.60, True, False), (-2.40, False, True)],
         label="10L diesel fire engine", idle=650, red=3800, gears=6, horn=(620, 830), turbo=0.30, flame=False,
         snd=dict(kind="piston", cyl=6, res=140, decay=90, harm=(0.4, 0.2), lope=0.14, noise=0.22, drive=1.8, tick=0.4)),
]

PLANE_MODELS = [
    dict(name="Sky Cruiser", cat="plane", kind="cessna", L=8.30, W=11.0, yb=0.35, hn=1.65, hb=1.60, ht=1.9, hr=2.4,
         wr=0.22, ww=0.12, wb=2.30, vmax=52, accel=6.0, grip=6.5, steer=0.90, brake=14, color=5, vlift=21,
         cr=0.95, exx=0.0, exy=0.9, trk=1.0, camk=1.3,
         label="180hp piston prop, high-wing trainer", idle=700, red=2700, gears=1, horn=(400, 500), turbo=0.0, flame=False,
         snd=dict(kind="piston", cyl=4, res=140, decay=90, harm=(0.6, 0.35), lope=0.10, noise=0.18, drive=2.0, tick=0.0)),
    dict(name="Barnstormer", cat="plane", kind="biplane", L=6.90, W=8.60, yb=0.30, hn=1.35, hb=1.30, ht=1.5, hr=2.0,
         wr=0.24, ww=0.10, wb=4.10, vmax=44, accel=5.2, grip=7.0, steer=1.20, brake=12, color=0, vlift=17,
         cr=0.85, exx=0.0, exy=0.9, trk=1.0, camk=1.2,
         label="9-cylinder radial, open-cockpit biplane", idle=600, red=2400, gears=1, horn=(380, 470), turbo=0.0, flame=False,
         snd=dict(kind="piston", cyl=9, res=110, decay=70, harm=(0.7, 0.4), lope=0.25, noise=0.20, drive=2.4, tick=0.0)),
    dict(name="Racer RX", cat="plane", kind="racer", L=6.20, W=6.80, yb=0.30, hn=1.30, hb=1.20, ht=1.5, hr=1.9,
         wr=0.20, ww=0.10, wb=2.60, vmax=78, accel=9.5, grip=7.5, steer=1.35, brake=16, color=1, vlift=28,
         cr=0.85, exx=0.0, exy=0.8, trk=0.9, camk=1.2,
         label="Supercharged air-racing prop", idle=900, red=3600, gears=1, horn=(520, 650), turbo=0.0, flame=False,
         snd=dict(kind="piston", cyl=6, res=260, decay=160, harm=(0.5, 0.4), lope=0.04, noise=0.14, drive=2.4, tick=0.0)),
    dict(name="Viper Jet", cat="plane", kind="fighter", L=15.0, W=9.80, yb=0.40, hn=1.55, hb=1.50, ht=2.2, hr=2.4,
         wr=0.30, ww=0.14, wb=5.20, vmax=110, accel=14.0, grip=7.0, steer=1.40, brake=22, color=9, vlift=34,
         cr=1.1, exx=0.0, exy=1.4, trk=1.4, camk=1.7,
         label="Afterburning turbofan fighter", idle=0, red=1, gears=1, horn=(700, 880), turbo=0.0, flame=True,
         snd=dict(kind="jet"), noz=[(0.0, 1.5, -7.85, 0.55)]),
    dict(name="Sky Liner", cat="plane", kind="airliner", L=18.5, W=19.0, yb=0.55, hn=2.4, hb=2.3, ht=3.0, hr=3.6,
         wr=0.40, ww=0.22, wb=7.20, vmax=70, accel=5.2, grip=6.0, steer=0.55, brake=18, color=5, vlift=31,
         cr=1.7, exx=0.0, exy=1.4, trk=2.0, camk=2.2,
         label="Twin-engine turbofan airliner", idle=0, red=1, gears=1, horn=(330, 415), turbo=0.0, flame=False,
         snd=dict(kind="jet"), noz=[(-3.9, 1.0, -1.3, 0.4), (3.9, 1.0, -1.3, 0.4)]),
    dict(name="Bush Hopper", cat="plane", kind="bush", L=8.80, W=12.5, yb=0.60, hn=1.75, hb=1.65, ht=2.0, hr=2.5,
         wr=0.22, ww=0.12, wb=3.40, vmax=42, accel=5.5, grip=6.8, steer=0.85, brake=14, color=1, vlift=17,
         cr=1.0, exx=0.0, exy=1.0, trk=1.5, camk=1.4,
         label="300hp amphibian bush plane", idle=700, red=2600, gears=1, horn=(420, 520), turbo=0.0, flame=False,
         snd=dict(kind="piston", cyl=6, res=120, decay=80, harm=(0.6, 0.35), lope=0.14, noise=0.20, drive=2.2, tick=0.0)),
    dict(name="Phantom Wing", cat="plane", kind="stealth", L=9.50, W=22.0, yb=0.40, hn=1.1, hb=1.1, ht=1.6, hr=1.9,
         wr=0.28, ww=0.14, wb=3.80, vmax=95, accel=9.0, grip=6.5, steer=0.95, brake=18, color=8, vlift=32,
         cr=2.2, exx=0.0, exy=1.0, trk=1.6, camk=2.0,
         label="Stealth flying wing", idle=0, red=1, gears=1, horn=(250, 310), turbo=0.0, flame=False,
         snd=dict(kind="jet"), noz=[(-1.0, 1.03, -3.65, 0.3), (1.0, 1.03, -3.65, 0.3)]),
]

EXTRA_TRUCKS = [
    dict(name="Titan Beast", cat="truck", kind="monster", L=5.60, W=3.60, yb=1.10, hn=2.70, hb=2.80, ht=2.80, hr=3.90,
         wr=1.50, ww=1.20, wb=3.50, vmax=80, accel=18.0, grip=5.8, steer=0.95, brake=30, color=1,
         cr=1.65, exx=0.85, exy=1.40, trk=1.25, ax=[(1.75, True, False), (-1.75, False, False)],
         label="12.0L twin-turbo V8 monster", idle=800, red=6800, gears=5, horn=(190, 240), turbo=0.30, flame=True,
         snd=dict(kind="piston", cyl=8, res=100, decay=70, harm=(0.8, 0.6), lope=0.45, noise=0.18, drive=3.4, tick=0.0)),
]
VEHICLES = CAR_MODELS + BIKE_MODELS + TRUCK_MODELS + PLANE_MODELS + EXTRA_TRUCKS
_CAMK = {"Road Titan": 1.7, "Fuel Tanker": 1.5, "Quarry King": 1.35, "Cargo Hauler": 1.2, "Rescue 7": 1.35,
         "Monster Crusher": 1.25, "Titan Beast": 1.35, "Falcon 1000": 0.8, "Viper RR": 0.8, "Iron Outlaw": 0.85, "Dune Explorer": 0.85,
         "Mud Hawk 450": 0.8, "Zippy 125": 0.75, "Volt Phantom": 0.8}
for _v in VEHICLES:
    if _v["name"] in _CAMK:
        _v["camk"] = _CAMK[_v["name"]]
for _i, _v in enumerate(VEHICLES):
    _v["idx"] = _i

# garage categories   sref / aref: values that fill the speed / acceleration bars
CATS = [
    dict(key="car", name="CAR", plural="cars", sref=80.0, aref=18.0,
         tip="Race, drift and drag. Nitro on SHIFT."),
    dict(key="bike", name="BIKE", plural="bikes", sref=80.0, aref=19.0,
         tip="Bikes lean into corners and pop wheelies. Narrow = easy to weave through traffic."),
    dict(key="truck", name="TRUCK", plural="trucks", sref=75.0, aref=16.0,
         tip="Heavy and slow to turn, but nothing stops a truck. Plan your corners!"),
    dict(key="plane", name="AIRPLANE", plural="airplanes", sref=115.0, aref=14.0,
         tip="W/S throttle, A/D bank, UP/DOWN arrows pitch. Take off, then land back on the road!"),
]
CAT_INDEX = dict((c["key"], [i for i, v in enumerate(VEHICLES) if v["cat"] == c["key"]]) for c in CATS)
CAT_KEYS = [c["key"] for c in CATS]


def vehicle_cat(mi):
    return VEHICLES[mi]["cat"]


# =============================================================================
#  SMALL HELPERS
# =============================================================================
def clamp(v, lo, hi):
    return lo if v < lo else hi if v > hi else v


def lerp(a, b, t):
    return a + (b - a) * t


def wrap_angle(a):
    return (a + math.pi) % (2.0 * math.pi) - math.pi


def window_size():
    try:
        return pygame.display.get_window_size()
    except Exception:
        return pygame.display.get_surface().get_size()


# =============================================================================
#  OPENGL DRAWING PRIMITIVES
# =============================================================================
def draw_box(x0, y0, z0, x1, y1, z1):
    glBegin(GL_QUADS)
    glNormal3f(0, 1, 0)
    glVertex3f(x0, y1, z0); glVertex3f(x0, y1, z1); glVertex3f(x1, y1, z1); glVertex3f(x1, y1, z0)
    glNormal3f(0, 0, 1)
    glVertex3f(x0, y0, z1); glVertex3f(x1, y0, z1); glVertex3f(x1, y1, z1); glVertex3f(x0, y1, z1)
    glNormal3f(0, 0, -1)
    glVertex3f(x1, y0, z0); glVertex3f(x0, y0, z0); glVertex3f(x0, y1, z0); glVertex3f(x1, y1, z0)
    glNormal3f(1, 0, 0)
    glVertex3f(x1, y0, z1); glVertex3f(x1, y0, z0); glVertex3f(x1, y1, z0); glVertex3f(x1, y1, z1)
    glNormal3f(-1, 0, 0)
    glVertex3f(x0, y0, z0); glVertex3f(x0, y0, z1); glVertex3f(x0, y1, z1); glVertex3f(x0, y1, z0)
    glNormal3f(0, -1, 0)
    glVertex3f(x0, y0, z0); glVertex3f(x1, y0, z0); glVertex3f(x1, y0, z1); glVertex3f(x0, y0, z1)
    glEnd()


def draw_textured_walls(x0, z0, x1, z1, ya, yb, ux, uz, v):
    glBegin(GL_QUADS)
    glNormal3f(0, 0, 1)
    glTexCoord2f(0, 0); glVertex3f(x0, ya, z1)
    glTexCoord2f(ux, 0); glVertex3f(x1, ya, z1)
    glTexCoord2f(ux, v); glVertex3f(x1, yb, z1)
    glTexCoord2f(0, v); glVertex3f(x0, yb, z1)
    glNormal3f(0, 0, -1)
    glTexCoord2f(0, 0); glVertex3f(x1, ya, z0)
    glTexCoord2f(ux, 0); glVertex3f(x0, ya, z0)
    glTexCoord2f(ux, v); glVertex3f(x0, yb, z0)
    glTexCoord2f(0, v); glVertex3f(x1, yb, z0)
    glNormal3f(1, 0, 0)
    glTexCoord2f(0, 0); glVertex3f(x1, ya, z1)
    glTexCoord2f(uz, 0); glVertex3f(x1, ya, z0)
    glTexCoord2f(uz, v); glVertex3f(x1, yb, z0)
    glTexCoord2f(0, v); glVertex3f(x1, yb, z1)
    glNormal3f(-1, 0, 0)
    glTexCoord2f(0, 0); glVertex3f(x0, ya, z0)
    glTexCoord2f(uz, 0); glVertex3f(x0, ya, z1)
    glTexCoord2f(uz, v); glVertex3f(x0, yb, z1)
    glTexCoord2f(0, v); glVertex3f(x0, yb, z0)
    glEnd()


def loft(points):
    """Draw a solid from a side profile. points = [(z, y, half_width), ...] (closed loop)."""
    n = len(points)
    cz = sum(p[0] for p in points) / n
    cy = sum(p[1] for p in points) / n
    for sgn in (1, -1):
        glNormal3f(sgn, 0, 0)
        glBegin(GL_POLYGON)
        for (z, y, w) in points:
            glVertex3f(sgn * w, y, z)
        glEnd()
    glBegin(GL_QUADS)
    for i in range(n):
        z0, y0, w0 = points[i]
        z1, y1, w1 = points[(i + 1) % n]
        a = (w0, y0, z0); b = (w1, y1, z1); c = (-w1, y1, z1); d = (-w0, y0, z0)
        ux, uy, uz = b[0] - a[0], b[1] - a[1], b[2] - a[2]
        vx, vy, vz = d[0] - a[0], d[1] - a[1], d[2] - a[2]
        nx = uy * vz - uz * vy
        ny = uz * vx - ux * vz
        nz = ux * vy - uy * vx
        ln = math.sqrt(nx * nx + ny * ny + nz * nz)
        if ln < 1e-9:
            continue
        nx, ny, nz = nx / ln, ny / ln, nz / ln
        if ny * ((y0 + y1) * 0.5 - cy) + nz * ((z0 + z1) * 0.5 - cz) < 0:
            nx, ny, nz = -nx, -ny, -nz
        glNormal3f(nx, ny, nz)
        glVertex3f(*a); glVertex3f(*b); glVertex3f(*c); glVertex3f(*d)
    glEnd()


# =============================================================================
#  TEXTURES  (all generated in code - no image files needed)
# =============================================================================
TEX = {}
ANISO = 0.0


def clamp255(v):
    return int(clamp(v, 0, 255))


def make_texture(surface, mipmap=True, clamp_edge=False):
    w, h = surface.get_size()
    data = pygame.image.tostring(surface, "RGBA", True)
    tid = glGenTextures(1)
    glBindTexture(GL_TEXTURE_2D, tid)
    glPixelStorei(GL_UNPACK_ALIGNMENT, 1)
    wrap = GL_CLAMP_TO_EDGE if clamp_edge else GL_REPEAT
    glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_WRAP_S, wrap)
    glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_WRAP_T, wrap)
    glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MAG_FILTER, GL_LINEAR)
    if mipmap:
        glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MIN_FILTER, GL_LINEAR_MIPMAP_LINEAR)
        gluBuild2DMipmaps(GL_TEXTURE_2D, GL_RGBA, w, h, GL_RGBA, GL_UNSIGNED_BYTE, data)
        if ANISO > 1.0:
            try:
                glTexParameterf(GL_TEXTURE_2D, 0x84FE, ANISO)   # GL_TEXTURE_MAX_ANISOTROPY_EXT
            except Exception:
                pass
    else:
        glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MIN_FILTER, GL_LINEAR)
        glTexImage2D(GL_TEXTURE_2D, 0, GL_RGBA, w, h, 0, GL_RGBA, GL_UNSIGNED_BYTE, data)
    return tid


def surf_noise(base, var, seed, specks=0):
    rnd = random.Random(seed)
    s = pygame.Surface((128, 128))
    for y in range(128):
        for x in range(128):
            v = rnd.randint(-var, var)
            s.set_at((x, y), (clamp255(base[0] + v), clamp255(base[1] + v * 0.8), clamp255(base[2] + v * 0.6)))
    for _ in range(specks):
        v = rnd.randint(25, 60)
        s.set_at((rnd.randrange(128), rnd.randrange(128)),
                 (clamp255(base[0] + v), clamp255(base[1] + v), clamp255(base[2] + v)))
    return s


def surf_pavement():
    s = pygame.Surface((128, 128))
    rnd = random.Random(3)
    for ty in range(2):
        for tx in range(2):
            sh = rnd.randint(-8, 8)
            s.fill((176 + sh, 174 + sh, 168 + sh), (tx * 64, ty * 64, 64, 64))
    for _ in range(1200):
        x, y = rnd.randrange(128), rnd.randrange(128)
        c = s.get_at((x, y))
        v = rnd.randint(-10, 10)
        s.set_at((x, y), (clamp255(c[0] + v), clamp255(c[1] + v), clamp255(c[2] + v)))
    for k in (0, 64):
        pygame.draw.rect(s, (112, 110, 105), (k, 0, 2, 128))
        pygame.draw.rect(s, (112, 110, 105), (0, k, 128, 2))
    return s


def surf_glass():
    s = pygame.Surface((128, 128))
    s.fill((52, 60, 72))
    rnd = random.Random(11)
    for cy in range(2):
        for cx in range(2):
            x0, y0, w, h = cx * 64 + 4, cy * 64 + 6, 56, 50
            sh = rnd.randint(-12, 14)
            for yy in range(h):
                t = yy / float(h - 1)
                c = (clamp255(105 + sh - 55 * t), clamp255(150 + sh - 55 * t), clamp255(190 + sh - 45 * t))
                pygame.draw.line(s, c, (x0, y0 + yy), (x0 + w - 1, y0 + yy))
            pygame.draw.line(s, (200, 225, 245), (x0 + 6, y0 + h - 3), (x0 + 28, y0 + 3), 3)
            pygame.draw.line(s, (170, 200, 225), (x0 + 16, y0 + h - 3), (x0 + 34, y0 + 10), 2)
    return s


def surf_office():
    s = pygame.Surface((128, 128))
    s.fill((226, 222, 212))
    rnd = random.Random(15)
    for cy in range(2):
        for cx in range(2):
            x0, y0, w, h = cx * 64 + 10, cy * 64 + 12, 44, 38
            pygame.draw.rect(s, (150, 148, 140), (x0 - 2, y0 - 2, w + 4, h + 4))
            sh = rnd.randint(-10, 12)
            for yy in range(h):
                t = yy / float(h - 1)
                c = (clamp255(58 + sh - 22 * t), clamp255(82 + sh - 25 * t), clamp255(110 + sh - 30 * t))
                pygame.draw.line(s, c, (x0, y0 + yy), (x0 + w - 1, y0 + yy))
            pygame.draw.line(s, (130, 145, 160), (x0 + w // 2, y0), (x0 + w // 2, y0 + h - 1), 2)
            pygame.draw.rect(s, (190, 186, 176), (x0 - 4, y0 + h + 2, w + 8, 3))
    pygame.draw.rect(s, (200, 196, 186), (0, 62, 128, 2))
    pygame.draw.rect(s, (200, 196, 186), (0, 126, 128, 2))
    return s


def surf_brick():
    s = pygame.Surface((128, 128))
    s.fill((182, 170, 158))
    rnd = random.Random(21)
    for row in range(16):
        y = row * 8
        off = 0 if row % 2 == 0 else 8
        for bx in range(-1, 9):
            x = bx * 16 + off
            c = (rnd.randint(140, 172), rnd.randint(66, 84), rnd.randint(50, 64))
            pygame.draw.rect(s, c, (x + 1, y + 1, 14, 6))
    for cy in range(2):
        for cx in range(2):
            x0, y0, w, h = cx * 64 + 14, cy * 64 + 10, 36, 40
            pygame.draw.rect(s, (236, 234, 226), (x0 - 3, y0 - 3, w + 6, h + 6))
            pygame.draw.rect(s, (46, 58, 76), (x0, y0, w, h))
            pygame.draw.line(s, (236, 234, 226), (x0 + w // 2, y0), (x0 + w // 2, y0 + h - 1), 2)
            pygame.draw.line(s, (236, 234, 226), (x0, y0 + h // 2), (x0 + w - 1, y0 + h // 2), 2)
            pygame.draw.rect(s, (210, 206, 196), (x0 - 5, y0 + h + 3, w + 10, 3))
    return s


def surf_soft():
    """Soft round blob used by smoke, flames and sparks."""
    s = pygame.Surface((64, 64), pygame.SRCALPHA)
    for y in range(64):
        for x in range(64):
            d = math.hypot(x - 31.5, y - 31.5) / 32.0
            a = clamp(1.0 - d, 0.0, 1.0)
            s.set_at((x, y), (255, 255, 255, int(255 * a * a * (3 - 2 * a))))
    return s


def build_textures():
    TEX["asphalt"] = make_texture(surf_noise((58, 58, 62), 12, 1, 140))
    TEX["grass"] = make_texture(surf_noise((70, 124, 52), 14, 2))
    TEX["pavement"] = make_texture(surf_pavement())
    TEX["glass"] = make_texture(surf_glass())
    TEX["office"] = make_texture(surf_office())
    TEX["brick"] = make_texture(surf_brick())
    TEX["soft"] = make_texture(surf_soft(), mipmap=False, clamp_edge=True)


# =============================================================================
#  SHARED DISPLAY LISTS: trees, wheels, clouds
# =============================================================================
LISTS = {}


def build_shared_lists():
    q = gluNewQuadric()
    base = glGenLists(4)
    LISTS["trunk"], LISTS["crown"], LISTS["wheel"], LISTS["clouds"] = base, base + 1, base + 2, base + 3

    glNewList(LISTS["trunk"], GL_COMPILE)
    glPushMatrix()
    glRotatef(-90, 1, 0, 0)
    gluCylinder(q, 0.30, 0.20, 1.0, 6, 1)
    glPopMatrix()
    glEndList()

    glNewList(LISTS["crown"], GL_COMPILE)
    gluSphere(q, 1.0, 8, 6)
    glEndList()

    # unit wheel: radius 1, width 1 (axis = Z), drawn centred on the origin
    glNewList(LISTS["wheel"], GL_COMPILE)
    glColor3f(0.07, 0.07, 0.08)
    glPushMatrix()
    glTranslatef(0, 0, -0.5)
    gluCylinder(q, 1.0, 1.0, 1.0, 20, 1)
    gluDisk(q, 0.0, 1.0, 20, 1)
    glTranslatef(0, 0, 1.0)
    gluDisk(q, 0.0, 1.0, 20, 1)
    glPopMatrix()
    for side in (-1, 1):
        z = side * 0.55
        glColor3f(0.74, 0.75, 0.80)
        glPushMatrix(); glTranslatef(0, 0, z); gluDisk(q, 0.0, 0.64, 20, 1); glPopMatrix()
        glColor3f(0.22, 0.22, 0.25)
        for k in range(5):
            glPushMatrix()
            glTranslatef(0, 0, z + side * 0.02)
            glRotatef(72 * k, 0, 0, 1)
            draw_box(0.0, -0.07, -0.01, 0.62, 0.07, 0.01)
            glPopMatrix()
        glColor3f(0.10, 0.10, 0.12)
        glPushMatrix(); glTranslatef(0, 0, z + side * 0.03); gluDisk(q, 0.0, 0.14, 12, 1); glPopMatrix()
    glEndList()

    # clouds
    rnd = random.Random(99)
    glNewList(LISTS["clouds"], GL_COMPILE)
    for _ in range(28):
        ang = rnd.uniform(0, 2 * math.pi)
        dist = rnd.uniform(350, 800)
        y = rnd.uniform(130, 230)
        cx, cz = math.cos(ang) * dist, math.sin(ang) * dist
        for _k in range(rnd.randint(3, 6)):
            glPushMatrix()
            glTranslatef(cx + rnd.uniform(-45, 45), y + rnd.uniform(-6, 6), cz + rnd.uniform(-30, 30))
            glScalef(rnd.uniform(35, 62), rnd.uniform(9, 14), rnd.uniform(25, 40))
            gluSphere(q, 1.0, 10, 6)
            glPopMatrix()
    glEndList()


# =============================================================================
#  CAR MODELS (built from simple shapes, cached as display lists)
# =============================================================================
_CAR_LISTS = {}
_TAIL_LISTS = {}
_SHADOW_LISTS = {}


def build_car_list(mi, color):
    m = CAR_MODELS[mi]
    L, W = m["L"], m["W"]
    hw, zf = W / 2.0, L / 2.0
    yb, hn, hb, ht, hr = m["yb"], m["hn"], m["hb"], m["ht"], m["hr"]
    wsb, wst, rrt, rwb = m["wsb"], m["wst"], m["rrt"], m["rwb"]

    lst = glGenLists(1)
    glNewList(lst, GL_COMPILE)

    # ---- paint ----
    glMaterialfv(GL_FRONT_AND_BACK, GL_SPECULAR, (0.55, 0.55, 0.55, 1.0))
    glMaterialf(GL_FRONT_AND_BACK, GL_SHININESS, 55.0)
    glColor3f(*color)
    loft([(zf, yb, 0.90 * hw), (zf, hn, 0.90 * hw), (zf - wsb, hb, hw),
          (zf - rwb, hb, hw), (-zf, ht, 0.93 * hw), (-zf, yb, 0.93 * hw)])

    glMaterialfv(GL_FRONT_AND_BACK, GL_SPECULAR, (0.9, 0.9, 0.9, 1.0))
    glMaterialf(GL_FRONT_AND_BACK, GL_SHININESS, 90.0)
    if m.get("open"):
        # roadster: dark cockpit, seats and a low windshield
        glColor3f(0.05, 0.05, 0.06)
        draw_box(-0.75 * hw, hb, zf - wsb - 0.15, 0.75 * hw, hb + 0.012, zf - rwb + 0.25)
        zc = zf - (wsb + rwb) * 0.5
        glColor3f(0.30, 0.10, 0.08)
        for sx in (-1, 1):
            draw_box(sx * 0.40 * hw - 0.24, hb, zc - 0.22, sx * 0.40 * hw + 0.24, hb + 0.18, zc + 0.28)
            draw_box(sx * 0.40 * hw - 0.24, hb, zc - 0.42, sx * 0.40 * hw + 0.24, hb + 0.55, zc - 0.30)
        glColor3f(0.10, 0.16, 0.24)
        loft([(zf - wsb, hb, 0.80 * hw), (zf - wsb - 0.55, hb + 0.38, 0.80 * hw),
              (zf - wsb - 0.62, hb + 0.38, 0.80 * hw), (zf - wsb - 0.07, hb, 0.80 * hw)])
    else:
        # glass cabin
        glColor3f(0.05, 0.07, 0.10)
        loft([(zf - wsb, hb, 0.93 * hw), (zf - wst, hr, 0.80 * hw),
              (zf - rrt, hr, 0.80 * hw), (zf - rwb, hb, 0.93 * hw)])
        # painted roof
        glMaterialfv(GL_FRONT_AND_BACK, GL_SPECULAR, (0.55, 0.55, 0.55, 1.0))
        glMaterialf(GL_FRONT_AND_BACK, GL_SHININESS, 55.0)
        glColor3f(*color)
        draw_box(-0.80 * hw, hr, zf - rrt, 0.80 * hw, hr + 0.035, zf - wst)
        if m.get("rails"):
            glColor3f(0.08, 0.08, 0.09)
            for sx in (-1, 1):
                draw_box(sx * 0.66 * hw - 0.03, hr + 0.035, zf - rrt + 0.1,
                         sx * 0.66 * hw + 0.03, hr + 0.10, zf - wst - 0.1)

    glMaterialfv(GL_FRONT_AND_BACK, GL_SPECULAR, (0.0, 0.0, 0.0, 1.0))

    # ---- hood scoop / wing ----
    if m.get("scoop"):
        zc = zf - wsb * 0.55
        hy = hn + (hb - hn) * 0.55
        glColor3f(0.04, 0.04, 0.05)
        draw_box(-0.30, hy, zc - 0.45, 0.30, hy + 0.13, zc + 0.45)
    if m.get("wing"):
        z0 = -zf + 0.45
        glColor3f(0.07, 0.07, 0.09)
        for sx in (-1, 1):
            draw_box(sx * 0.5 * hw - 0.05, ht - 0.03, z0 - 0.08, sx * 0.5 * hw + 0.05, ht + 0.30, z0 + 0.08)
            draw_box(sx * 0.92 * hw - 0.02, ht + 0.22, z0 - 0.32, sx * 0.92 * hw + 0.02, ht + 0.40, z0 + 0.32)
        draw_box(-0.92 * hw, ht + 0.28, z0 - 0.30, 0.92 * hw, ht + 0.34, z0 + 0.30)

    # ---- dark details: grill, splitter, diffuser, exhaust ----
    glColor3f(0.04, 0.04, 0.05)
    gy0 = max(yb + 0.02, hn - 0.40)
    draw_box(-0.36 * hw, gy0, zf - 0.01, 0.36 * hw, max(gy0 + 0.05, hn - 0.22), zf + 0.02)
    draw_box(-0.88 * hw, yb - 0.04, zf - 0.25, 0.88 * hw, yb + 0.04, zf + 0.10)
    draw_box(-0.85 * hw, yb - 0.02, -zf - 0.02, 0.85 * hw, yb + 0.12, -zf + 0.14)
    glColor3f(0.65, 0.66, 0.70)
    for sx in (-1, 1):
        draw_box(sx * 0.45 * hw - 0.06, yb + 0.02, -zf - 0.10, sx * 0.45 * hw + 0.06, yb + 0.14, -zf + 0.04)
    # number plate
    glColor3f(0.92, 0.92, 0.88)
    draw_box(-0.26, max(yb + 0.06, ht - 0.40), -zf - 0.02, 0.26, max(yb + 0.18, ht - 0.26), -zf + 0.005)
    # mirrors
    glColor3f(*color)
    for sx in (-1, 1):
        draw_box(min(sx * 0.93 * hw, sx * (hw + 0.14)), hb + 0.04, zf - wsb - 0.32,
                 max(sx * 0.93 * hw, sx * (hw + 0.14)), hb + 0.16, zf - wsb - 0.06)

    # ---- headlights (glowing) ----
    glDisable(GL_LIGHTING)
    glColor3f(1.0, 0.98, 0.85)
    for sx in (-1, 1):
        draw_box(sx * 0.60 * hw - 0.20, hn - 0.19, zf - 0.01, sx * 0.60 * hw + 0.20, hn - 0.07, zf + 0.02)
    # neon underglow
    if m.get("glow"):
        glDepthMask(GL_FALSE)
        glEnable(GL_BLEND)
        glBlendFunc(GL_SRC_ALPHA, GL_ONE)
        for k, a in ((0.0, 0.30), (0.45, 0.20)):
            glColor4f(m["glow"][0], m["glow"][1], m["glow"][2], a)
            glBegin(GL_QUADS)
            glVertex3f(-hw - 0.2 - k, 0.04, -zf - 0.2 - k); glVertex3f(hw + 0.2 + k, 0.04, -zf - 0.2 - k)
            glVertex3f(hw + 0.2 + k, 0.04, zf + 0.2 + k); glVertex3f(-hw - 0.2 - k, 0.04, zf + 0.2 + k)
            glEnd()
        glDisable(GL_BLEND)
        glDepthMask(GL_TRUE)
    glEnable(GL_LIGHTING)
    glEndList()
    return lst


def get_car_list(mi, color):
    key = (mi, color)
    if key not in _CAR_LISTS:
        _CAR_LISTS[key] = build_car_list(mi, color)
    return _CAR_LISTS[key]


def get_tail_list(mi, braking):
    key = (mi, bool(braking))
    if key not in _TAIL_LISTS:
        m = CAR_MODELS[mi]
        hw, zf, ht = m["W"] / 2.0, m["L"] / 2.0, m["ht"]
        lst = glGenLists(1)
        glNewList(lst, GL_COMPILE)
        glDisable(GL_LIGHTING)
        if braking:
            glColor3f(1.0, 0.12, 0.10)
        else:
            glColor3f(0.55, 0.03, 0.04)
        for sx in (-1, 1):
            draw_box(sx * 0.60 * hw - 0.22, ht - 0.24, -zf - 0.025, sx * 0.60 * hw + 0.22, ht - 0.10, -zf + 0.005)
        glEnable(GL_LIGHTING)
        glEndList()
        _TAIL_LISTS[key] = lst
    return _TAIL_LISTS[key]


def get_shadow_list(mi):
    if mi not in _SHADOW_LISTS:
        m = CAR_MODELS[mi]
        hw, zf = m["W"] / 2.0 + 0.15, m["L"] / 2.0 + 0.15
        lst = glGenLists(1)
        glNewList(lst, GL_COMPILE)
        glDisable(GL_LIGHTING)
        glEnable(GL_BLEND)
        glBlendFunc(GL_SRC_ALPHA, GL_ONE_MINUS_SRC_ALPHA)
        glDepthMask(GL_FALSE)
        glEnable(GL_POLYGON_OFFSET_FILL)
        glPolygonOffset(-2.0, -2.0)
        glColor4f(0, 0, 0, 0.38)
        glBegin(GL_QUADS)
        glVertex3f(-hw, 0.03, -zf); glVertex3f(hw, 0.03, -zf); glVertex3f(hw, 0.03, zf); glVertex3f(-hw, 0.03, zf)
        glEnd()
        glDisable(GL_POLYGON_OFFSET_FILL)
        glDepthMask(GL_TRUE)
        glDisable(GL_BLEND)
        glEnable(GL_LIGHTING)
        glEndList()
        _SHADOW_LISTS[mi] = lst
    return _SHADOW_LISTS[mi]


def draw_car(mi, color, steer=0.0, spin=0.0, braking=False, roll=0.0, pitch=0.0, shadow=True):
    """Draw a car at the current matrix origin (car faces +Z). steer: + = right turn."""
    m = CAR_MODELS[mi]
    if shadow:
        glCallList(get_shadow_list(mi))
    glPushMatrix()
    glTranslatef(0, 0.45, 0)
    if roll:
        glRotatef(roll, 0, 0, 1)
    if pitch:
        glRotatef(pitch, 1, 0, 0)
    glTranslatef(0, -0.45, 0)
    glCallList(get_car_list(mi, color))
    glCallList(get_tail_list(mi, braking))
    wx = m["W"] / 2.0 - 0.05
    wr, ww, hwb = m["wr"], m["ww"], m["wb"] / 2.0
    for sx in (1, -1):
        for z, front in ((hwb, True), (-hwb, False)):
            glPushMatrix()
            glTranslatef(sx * wx, wr, z)
            if front:
                glRotatef(-math.degrees(steer), 0, 1, 0)
            glRotatef(90, 0, 1, 0)
            glRotatef(spin, 0, 0, 1)
            glScalef(wr, wr, ww)
            glCallList(LISTS["wheel"])
            glPopMatrix()
    glPopMatrix()


def place_car(x, y, z, heading, mi, color, **kw):
    glPushMatrix()
    glTranslatef(x, y, z)
    glRotatef(math.degrees(heading), 0, 1, 0)
    draw_car(mi, color, **kw)
    glPopMatrix()


# =============================================================================
#  VEHICLE MODELS: bikes, trucks, aeroplanes  (boxes, tubes, wings, cylinders)
#  Every model faces +Z, is centred on the origin and stands on y = 0.
# =============================================================================
_VQ = []


def vquad():
    if not _VQ:
        _VQ.append(gluNewQuadric())
    return _VQ[0]


def shade(c, k):
    return (clamp(c[0] * k, 0, 1), clamp(c[1] * k, 0, 1), clamp(c[2] * k, 0, 1))


def mixc(a, b, t):
    return (a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t, a[2] + (b[2] - a[2]) * t)


def _mat(spec, shin):
    glMaterialfv(GL_FRONT_AND_BACK, GL_SPECULAR, (spec, spec, spec, 1.0))
    glMaterialf(GL_FRONT_AND_BACK, GL_SHININESS, shin)


def m_paint():
    _mat(0.55, 55.0)


def m_chrome():
    _mat(0.95, 100.0)


def m_matte():
    _mat(0.0, 1.0)


def glow_on(c):
    glDisable(GL_LIGHTING)
    glColor3f(c[0], c[1], c[2])


def glow_off():
    glEnable(GL_LIGHTING)


def solid_face(pts, ctr):
    """One flat polygon whose normal points away from the solid's centre."""
    n = len(pts)
    nx = ny = nz = 0.0
    for i in range(n):
        a, b = pts[i], pts[(i + 1) % n]
        nx += (a[1] - b[1]) * (a[2] + b[2])
        ny += (a[2] - b[2]) * (a[0] + b[0])
        nz += (a[0] - b[0]) * (a[1] + b[1])
    ln = math.sqrt(nx * nx + ny * ny + nz * nz)
    if ln < 1e-9:
        return
    nx, ny, nz = nx / ln, ny / ln, nz / ln
    cx = sum(p[0] for p in pts) / n
    cy = sum(p[1] for p in pts) / n
    cz = sum(p[2] for p in pts) / n
    if nx * (cx - ctr[0]) + ny * (cy - ctr[1]) + nz * (cz - ctr[2]) < 0:
        nx, ny, nz = -nx, -ny, -nz
        pts = pts[::-1]
    glNormal3f(nx, ny, nz)
    glBegin(GL_POLYGON)
    for p in pts:
        glVertex3f(p[0], p[1], p[2])
    glEnd()


def hexa(p):
    """Convex solid from 8 points: bottom 0-3 and top 4-7 (same order)."""
    ctr = (sum(q[0] for q in p) / 8.0, sum(q[1] for q in p) / 8.0, sum(q[2] for q in p) / 8.0)
    for f in ((0, 1, 2, 3), (4, 5, 6, 7), (0, 1, 5, 4), (1, 2, 6, 5), (2, 3, 7, 6), (3, 0, 4, 7)):
        solid_face([p[i] for i in f], ctr)


def prism_xz(poly, y0, y1):
    """Convex polygon [(x, z)...] extruded between y0 and y1."""
    n = len(poly)
    ctr = (sum(q[0] for q in poly) / n, (y0 + y1) / 2.0, sum(q[1] for q in poly) / n)
    top = [(q[0], y1, q[1]) for q in poly]
    bot = [(q[0], y0, q[1]) for q in poly]
    solid_face(top, ctr)
    solid_face(bot, ctr)
    for i in range(n):
        j = (i + 1) % n
        solid_face([bot[i], bot[j], top[j], top[i]], ctr)


def prism_yz(poly, x0, x1):
    """Convex polygon [(y, z)...] extruded between x0 and x1 (fins, side panels)."""
    n = len(poly)
    ctr = ((x0 + x1) / 2.0, sum(q[0] for q in poly) / n, sum(q[1] for q in poly) / n)
    a = [(x0, q[0], q[1]) for q in poly]
    b = [(x1, q[0], q[1]) for q in poly]
    solid_face(a, ctr)
    solid_face(b, ctr)
    for i in range(n):
        j = (i + 1) % n
        solid_face([a[i], a[j], b[j], b[i]], ctr)


def wing(x0, x1, le0, te0, le1, te1, y0, t0, y1=None, t1=None):
    """Tapered, swept wing panel from x0 (root) to x1 (tip). le/te = leading/trailing edge z."""
    y1 = y0 if y1 is None else y1
    t1 = t0 * 0.6 if t1 is None else t1
    hexa([(x0, y0 - t0 / 2, le0), (x0, y0 - t0 / 2, te0), (x1, y1 - t1 / 2, te1), (x1, y1 - t1 / 2, le1),
          (x0, y0 + t0 / 2, le0), (x0, y0 + t0 / 2, te0), (x1, y1 + t1 / 2, te1), (x1, y1 + t1 / 2, le1)])


def tube(secs, sides=16, cap0=True, cap1=True):
    """Smooth elliptical body. secs = [(z, cx, cy, rx, ry), ...] with z increasing."""
    n = len(secs)
    rad = [(s[3] + s[4]) * 0.5 for s in secs]
    slope = []
    for i in range(n):
        a, b = max(0, i - 1), min(n - 1, i + 1)
        dz = secs[b][0] - secs[a][0]
        slope.append((rad[b] - rad[a]) / dz if abs(dz) > 1e-9 else 0.0)
    glBegin(GL_QUADS)
    for i in range(n - 1):
        for k in range(sides):
            for (ii, kk) in ((i, k), (i, k + 1), (i + 1, k + 1), (i + 1, k)):
                z, cx, cy, rx, ry = secs[ii]
                a = 2 * math.pi * (kk % sides) / sides
                nx, ny = math.cos(a) / max(rx, 1e-3), math.sin(a) / max(ry, 1e-3)
                ln = math.hypot(nx, ny)
                glNormal3f(nx / ln, ny / ln, -slope[ii])
                glVertex3f(cx + rx * math.cos(a), cy + ry * math.sin(a), z)
    glEnd()
    for (ii, nz, ok) in ((0, -1.0, cap0), (n - 1, 1.0, cap1)):
        z, cx, cy, rx, ry = secs[ii]
        if ok and (rx + ry) > 0.04:
            glNormal3f(0, 0, nz)
            glBegin(GL_POLYGON)
            for k in range(sides):
                a = 2 * math.pi * k / sides
                glVertex3f(cx + rx * math.cos(a), cy + ry * math.sin(a), z)
            glEnd()


def ell(cx, cy, cz, rx, ry, rz, sl=14, st=9):
    glPushMatrix()
    glTranslatef(cx, cy, cz)
    glScalef(rx, ry, rz)
    gluSphere(vquad(), 1.0, sl, st)
    glPopMatrix()


def rod(a, b, r0, r1=None, sl=10, caps=False):
    """Cylinder from point a to point b."""
    dx, dy, dz = b[0] - a[0], b[1] - a[1], b[2] - a[2]
    ln = math.sqrt(dx * dx + dy * dy + dz * dz)
    if ln < 1e-6:
        return
    r1 = r0 if r1 is None else r1
    glPushMatrix()
    glTranslatef(a[0], a[1], a[2])
    if math.hypot(dx, dy) > 1e-6:
        glRotatef(math.degrees(math.acos(clamp(dz / ln, -1, 1))), -dy, dx, 0)
    elif dz < 0:
        glRotatef(180, 1, 0, 0)
    gluCylinder(vquad(), r0, r1, ln, sl, 1)
    if caps:
        gluDisk(vquad(), 0.0, r0, sl, 1)
        glTranslatef(0, 0, ln)
        gluDisk(vquad(), 0.0, r1, sl, 1)
    glPopMatrix()


def bx(x0, y0, z0, x1, y1, z1):
    draw_box(min(x0, x1), min(y0, y1), min(z0, z1), max(x0, x1), max(y0, y1), max(z0, z1))


def wheel_at(x, y, z, r, w, spin=0.0, flip=1):
    glPushMatrix()
    glTranslatef(x, y, z)
    glRotatef(90, 0, 1, 0)
    glRotatef(spin, 0, 0, 1)
    glScalef(r, r, w)
    glCallList(LISTS["wheel"])
    glPopMatrix()


def headlight_box(x, y, z, w, h, col=(1.0, 0.98, 0.85)):
    glow_on(col)
    bx(x - w, y - h, z - 0.02, x + w, y + h, z + 0.03)
    glow_off()


COL_DARK = (0.06, 0.06, 0.07)
COL_METAL = (0.62, 0.64, 0.68)
COL_GLASS = (0.05, 0.08, 0.12)
COL_RUBBER = (0.10, 0.10, 0.11)


# --------------------------------------------------------------------------- BIKES
def _bike_rider(hip, sh, head, grip, knee, peg, jacket, helmet, gx=0.34):
    m_matte()
    glColor3f(*jacket)
    rod((0, hip[0], hip[1]), (0, sh[0], sh[1]), 0.17, 0.19, 10, True)
    ell(0, sh[0] + 0.02, sh[1] + 0.02, 0.23, 0.12, 0.14)
    glColor3f(*shade(jacket, 0.8))
    for sx in (-1, 1):
        rod((sx * 0.21, sh[0], sh[1]), (sx * gx, grip[0], grip[1]), 0.06, 0.05, 8)           # arms
        rod((sx * 0.15, hip[0], hip[1]), (sx * 0.22, knee[0], knee[1]), 0.095, 0.08, 8)      # thighs
        rod((sx * 0.22, knee[0], knee[1]), (sx * 0.23, peg[0], peg[1]), 0.075, 0.065, 8)     # shins
    glColor3f(0.05, 0.05, 0.06)
    for sx in (-1, 1):
        ell(sx * gx, grip[0], grip[1], 0.06, 0.06, 0.07, 8, 6)
        bx(sx * 0.23 - 0.05, peg[0] - 0.06, peg[1] - 0.06, sx * 0.23 + 0.05, peg[0] + 0.04, peg[1] + 0.16)
    m_paint()
    glColor3f(*helmet)
    ell(0, head[0], head[1], 0.145, 0.16, 0.18)
    m_chrome()
    glColor3f(0.04, 0.05, 0.07)
    ell(0, head[0] + 0.01, head[1] + 0.10, 0.125, 0.07, 0.10)
    m_matte()


def build_bike(mi, color):
    m = VEHICLES[mi]
    b, kind, wb = m["bk"], m["kind"], m["wb"]
    zr, zf = -wb / 2.0, wb / 2.0
    rf, rr = b["rf"], b["rr"]
    rake = math.radians(b["rake"])
    fl = b["fl"]
    hy, hz = rf + fl * math.cos(rake), zf - fl * math.sin(rake)
    dark, metal = COL_DARK, COL_METAL
    jacket = {"naked": (0.12, 0.12, 0.14), "sport": (0.9, 0.9, 0.92), "cruiser": (0.22, 0.14, 0.08),
              "adventure": (0.25, 0.32, 0.20), "dirt": (0.9, 0.35, 0.05), "scooter": (0.2, 0.3, 0.6),
              "electric": (0.1, 0.1, 0.12)}[kind]
    helmet = mixc(color, (1, 1, 1), 0.25) if kind != "cruiser" else (0.12, 0.12, 0.12)
    body = glGenLists(1)
    glNewList(body, GL_COMPILE)
    m_matte()
    # ---- swingarm, shock, engine
    glColor3f(*dark)
    for sx in (-1, 1):
        rod((sx * 0.10, 0.46, zr + 0.40), (sx * 0.095, rr, zr), 0.035, 0.03, 8)
    glColor3f(0.95, 0.65, 0.05) if kind in ("dirt", "adventure", "sport") else glColor3f(*metal)
    rod((0, 0.78, zr + 0.28), (0, 0.50, zr + 0.42), 0.04, 0.04, 8)
    if kind == "scooter":
        glColor3f(0.2, 0.2, 0.22)
        bx(-0.10, 0.20, zr - 0.10, 0.10, 0.42, zr + 0.55)
    elif kind == "electric":
        glColor3f(0.10, 0.11, 0.13)
        bx(-0.12, 0.30, -0.32, 0.12, 0.72, 0.38)
        glow_on((0.0, 0.85, 1.0))
        bx(-0.125, 0.40, -0.20, 0.125, 0.43, 0.30)
        bx(-0.125, 0.55, -0.20, 0.125, 0.58, 0.30)
        glow_off()
    else:
        glColor3f(0.20, 0.21, 0.24)
        big = 0.21 if kind == "cruiser" else 0.16
        bx(-big, 0.26, -0.28, big, 0.62, 0.30)
        glColor3f(*metal)
        m_chrome()
        if kind == "cruiser":
            for sx in (-1, 1):                                       # chrome V-twin cylinders
                rod((sx * 0.12, 0.62, -0.05), (sx * 0.30, 0.80, -0.05), 0.09, 0.09, 12, True)
                rod((sx * 0.12, 0.62, 0.22), (sx * 0.30, 0.80, 0.22), 0.09, 0.09, 12, True)
        else:
            bx(-0.13, 0.62, -0.12, 0.13, 0.76, 0.28)
        m_matte()
    # ---- frame
    glColor3f(*(color if kind == "naked" else dark))
    rod((0.0, hy - 0.04, hz), (0.11, 0.68, zr + 0.45), 0.032, 0.032, 8)
    rod((0.0, hy - 0.04, hz), (-0.11, 0.68, zr + 0.45), 0.032, 0.032, 8)
    rod((0.0, hy - 0.10, hz), (0.0, 0.30, 0.0), 0.03, 0.03, 8)
    # ---- tank / bodywork (paint)
    m_paint()
    glColor3f(*color)
    seat_y = {"naked": 0.84, "sport": 0.84, "cruiser": 0.68, "adventure": 1.02, "dirt": 1.0,
              "scooter": 0.78, "electric": 0.86}[kind]
    if kind == "naked":
        ell(0, hy - 0.04, hz - 0.30, 0.17, 0.13, 0.32)
        ell(0, 0.82, zr + 0.10, 0.12, 0.08, 0.30)
        bx(-0.07, 0.33, zr - 0.10, 0.07, 0.38, zr + 0.18)
    elif kind == "sport":
        tube([(zr - 0.10, 0, 0.82, 0.05, 0.05), (zr + 0.05, 0, 0.86, 0.12, 0.10), (zr + 0.40, 0, 0.88, 0.14, 0.13),
              (-0.1, 0, 0.92, 0.17, 0.20)], 12)
        ell(0, hy + 0.0, hz - 0.28, 0.18, 0.13, 0.30)
        # fairing nose + side panels + screen
        tube([(hz - 0.28, 0, 0.58, 0.20, 0.30), (hz - 0.05, 0, 0.66, 0.21, 0.30), (zf + 0.02, 0, 0.82, 0.10, 0.16)], 14)
        for sx in (-1, 1):
            rod((sx * 0.21, 0.32, hz - 0.35), (sx * 0.19, 0.78, hz - 0.1), 0.03, 0.03, 6)
            ell(sx * 0.17, 0.52, 0.05, 0.05, 0.24, 0.40)
        m_chrome()
        glColor3f(0.15, 0.22, 0.30)
        prism_yz([(0.90, hz - 0.12), (1.20, hz - 0.30), (1.20, hz - 0.36), (0.90, hz - 0.35)], -0.14, 0.14)
        m_paint()
    elif kind == "cruiser":
        ell(0, hy - 0.02, hz - 0.30, 0.19, 0.14, 0.30)
        glColor3f(0.10, 0.10, 0.11)
        ell(0, 0.70, zr + 0.55, 0.10, 0.05, 0.14, 8, 6)
        glColor3f(*color)
        for sx in (-1, 1):                                                 # swept fender over the fat rear tyre
            bx(sx * 0.20 - 0.03, rr + 0.14, zr - 0.30, sx * 0.20 + 0.03, rr + 0.24, zr + 0.35)
        bx(-0.20, rr + 0.24, zr - 0.32, 0.20, rr + 0.29, zr + 0.36)
    elif kind == "adventure":
        ell(0, hy + 0.02, hz - 0.30, 0.20, 0.17, 0.32)
        ell(0, 1.02, zr + 0.25, 0.13, 0.08, 0.35)
        bx(-0.07, 0.62, zr - 0.18, 0.07, 0.70, zr + 0.20)
        glColor3f(0.12, 0.12, 0.13)                                       # panniers + rack
        for sx in (-1, 1):
            bx(sx * 0.30 - 0.10, 0.62, zr - 0.30, sx * 0.30 + 0.10, 1.00, zr + 0.25)
        bx(-0.25, 1.06, zr - 0.30, 0.25, 1.12, zr + 0.15)
        glColor3f(0.8, 0.8, 0.82)
        prism_yz([(1.20, hz - 0.05), (1.55, hz - 0.22), (1.55, hz - 0.28), (1.20, hz - 0.33)], -0.17, 0.17)
    elif kind == "dirt":
        ell(0, hy - 0.05, hz - 0.28, 0.12, 0.13, 0.27)
        bx(-0.06, hy - 0.14, hz - 0.01, 0.06, hy + 0.14, hz + 0.01)
        glColor3f(0.95, 0.95, 0.95)                                       # number plate
        bx(-0.14, hy + 0.0, hz + 0.06, 0.14, hy + 0.26, hz + 0.08)
        glColor3f(*color)
        for sx in (-1, 1):
            bx(sx * 0.09 - 0.015, 0.74, zr - 0.30, sx * 0.09 + 0.015, 0.98, zr + 0.35)
        bx(-0.09, 0.80, zr - 0.38, 0.09, 0.84, zr + 0.30)
    elif kind == "scooter":
        tube([(zr - 0.15, 0, 0.62, 0.20, 0.18), (zr + 0.25, 0, 0.66, 0.26, 0.26), (zr + 0.55, 0, 0.58, 0.20, 0.22)], 14)
        tube([(hz - 0.30, 0, 0.62, 0.22, 0.45), (hz - 0.05, 0, 0.70, 0.22, 0.38), (zf + 0.0, 0, 0.78, 0.12, 0.24)], 14)
        glColor3f(*shade(color, 0.85))
        bx(-0.22, 0.17, -0.20, 0.22, 0.24, hz - 0.30)                      # floorboard
        glColor3f(*color)
        ell(0, 0.26, zr + 0.10, 0.20, 0.06, 0.22, 8, 6)
    else:  # electric
        tube([(zr - 0.12, 0, 0.84, 0.05, 0.05), (zr + 0.15, 0, 0.88, 0.12, 0.10), (-0.1, 0, 0.92, 0.16, 0.14)], 12)
        ell(0, hy - 0.03, hz - 0.30, 0.17, 0.11, 0.32)
        for sx in (-1, 1):
            ell(sx * 0.15, 0.55, 0.05, 0.04, 0.22, 0.45)
    # ---- seat
    m_matte()
    glColor3f(0.08, 0.08, 0.09)
    zs0 = zr + (0.12 if kind in ("sport", "electric") else 0.0)
    bx(-0.14, seat_y - 0.06, zs0, 0.14, seat_y, hz - 0.45 if kind != "scooter" else hz - 0.50)
    # ---- exhaust
    m_chrome()
    glColor3f(0.78, 0.78, 0.82)
    if kind in ("naked", "sport"):
        rod((0.15, 0.30, 0.10), (0.17, 0.36, zr - 0.05), 0.045, 0.055, 10)
        rod((0.17, 0.36, zr - 0.05), (0.17, 0.44 if kind == "naked" else 0.50, zr - 0.35), 0.065, 0.065, 12, True)
    elif kind == "cruiser":
        for sx in (-1, 1):
            rod((sx * 0.20, 0.32, 0.25), (sx * 0.21, 0.30, zr - 0.15), 0.06, 0.07, 12)
            rod((sx * 0.21, 0.30, zr - 0.15), (sx * 0.21, 0.32, zr - 0.50), 0.08, 0.08, 12, True)
    elif kind in ("adventure", "dirt"):
        rod((0.15, 0.50, 0.10), (0.20, 0.70, zr + 0.2), 0.035, 0.04, 8)
        rod((0.20, 0.70, zr + 0.2), (0.20, 0.78 if kind == "adventure" else 0.9, zr - 0.2), 0.06, 0.06, 10, True)
    elif kind == "scooter":
        rod((0.14, 0.30, zr + 0.2), (0.14, 0.34, zr - 0.20), 0.06, 0.06, 10, True)
    m_matte()
    # ---- rider
    if kind == "naked":
        _bike_rider((0.92, -0.30), (1.32, -0.02), (1.52, 0.10), (hy + 0.12, hz + 0.10), (0.78, hz - 0.46), (0.38, -0.10), jacket, helmet)
    elif kind == "sport":
        _bike_rider((0.92, -0.38), (1.22, 0.10), (1.34, 0.24), (hy + 0.0, hz + 0.08), (0.80, hz - 0.45), (0.46, -0.22), jacket, helmet)
    elif kind == "cruiser":
        _bike_rider((0.76, -0.36), (1.18, -0.28), (1.45, -0.20), (hy + 0.30, hz - 0.06), (0.66, 0.30), (0.34, 0.34), jacket, helmet, 0.48)
    elif kind == "adventure":
        _bike_rider((1.05, -0.35), (1.50, -0.18), (1.72, -0.08), (hy + 0.14, hz + 0.06), (0.92, hz - 0.50), (0.52, -0.05), jacket, helmet)
    elif kind == "dirt":
        _bike_rider((1.02, -0.28), (1.44, -0.05), (1.64, 0.07), (hy + 0.16, hz + 0.0), (0.92, hz - 0.50), (0.52, -0.10), jacket, helmet)
    elif kind == "scooter":
        _bike_rider((0.84, -0.32), (1.24, -0.28), (1.45, -0.22), (hy + 0.14, hz - 0.02), (0.64, 0.30), (0.26, 0.42), jacket, helmet, 0.30)
    else:
        _bike_rider((0.94, -0.30), (1.28, 0.02), (1.46, 0.14), (hy + 0.08, hz + 0.08), (0.80, hz - 0.46), (0.42, -0.12), jacket, helmet)
    # ---- neon under-glow (electric)
    if m.get("glow"):
        glow_on(m["glow"])
        glEnable(GL_BLEND)
        glBlendFunc(GL_SRC_ALPHA, GL_ONE)
        glDepthMask(GL_FALSE)
        glColor4f(m["glow"][0], m["glow"][1], m["glow"][2], 0.35)
        bx(-0.12, 0.03, zr - 0.3, 0.12, 0.05, zf + 0.3)
        glDepthMask(GL_TRUE)
        glDisable(GL_BLEND)
        glow_off()
    glEndList()

    # ---- front end (turns with the handlebars)
    front = glGenLists(1)
    glNewList(front, GL_COMPILE)
    m_chrome()
    fork_col = (0.85, 0.7, 0.2) if kind in ("sport", "dirt", "adventure") else metal
    glColor3f(*fork_col)
    top = (hy + 0.06 * math.cos(rake), hz - 0.06 * math.sin(rake))
    for sx in (-1, 1):
        rod((sx * 0.085, rf, zf), (sx * 0.085, top[0], top[1]), 0.026, 0.032, 8)
    m_matte()
    glColor3f(*dark)
    bx(-0.11, top[0] - 0.02, top[1] - 0.04, 0.11, top[0] + 0.03, top[1] + 0.04)
    # fender
    glColor3f(*(color if kind not in ("naked", "scooter") else dark))
    m_paint()
    if kind == "dirt":
        bx(-0.07, rf + 0.16, zf - 0.20, 0.07, rf + 0.19, zf + 0.30)
    elif kind == "adventure":
        bx(-0.07, rf + 0.12, zf - 0.05, 0.07, rf + 0.15, zf + 0.30)
        bx(-0.07, rf + 0.10, zf + 0.28, 0.07, rf + 0.20, zf + 0.42)
    elif kind != "scooter":
        bx(-0.08, rf + 0.10, zf - 0.22, 0.08, rf + 0.13, zf + 0.18)
    m_matte()
    # bars
    gy, gz = (hy + 0.10, hz + 0.06)
    gx = 0.34
    if kind == "cruiser":
        gy, gz, gx = hy + 0.30, hz - 0.06, 0.48
        glColor3f(*metal)
        for sx in (-1, 1):
            rod((sx * 0.06, top[0] + 0.03, top[1]), (sx * gx, gy, gz), 0.016, 0.016, 8)
    elif kind == "sport":
        gy, gz, gx = hy - 0.02, hz + 0.05, 0.30
        glColor3f(*dark)
        for sx in (-1, 1):
            rod((sx * 0.09, top[0] - 0.02, top[1]), (sx * gx, gy, gz), 0.016, 0.016, 8)
    else:
        glColor3f(*metal)
        for sx in (-1, 1):
            rod((sx * 0.05, top[0] + 0.02, top[1]), (sx * gx, gy, gz), 0.016, 0.016, 8)
        rod((-gx * 0.5, gy - 0.03, gz - 0.02), (gx * 0.5, gy - 0.03, gz - 0.02), 0.014, 0.014, 6)
    glColor3f(0.05, 0.05, 0.05)
    for sx in (-1, 1):
        rod((sx * (gx - 0.07), gy, gz), (sx * (gx + 0.04), gy, gz), 0.024, 0.024, 8)
    # headlight / instruments
    if kind == "scooter":
        headlight_box(0, hy + 0.18, hz + 0.20, 0.10, 0.07)
    elif kind == "sport":
        headlight_box(0.0, hy - 0.02, hz + 0.34, 0.12, 0.05)
    else:
        glow_on((1.0, 0.97, 0.85))
        ell(0, hy + 0.06, hz + 0.12, 0.11, 0.11, 0.07, 10, 8)
        glow_off()
    if kind == "adventure":
        m_paint()
        glColor3f(0.12, 0.12, 0.13)
        prism_yz([(hy + 0.12, hz + 0.05), (hy + 0.50, hz - 0.08), (hy + 0.50, hz - 0.14), (hy + 0.12, hz - 0.06)], -0.14, 0.14)
        m_matte()
    glEndList()
    tail = (0.0, seat_y + 0.02, zr - (0.32 if kind in ("naked", "sport", "electric") else 0.20 if kind != "cruiser" else 0.38))
    return dict(body=body, front=front, hy=hy, hz=hz, rake=rake, tail=tail)


def get_bike(mi, color):
    key = ("bike", mi, color)
    if key not in _VEH_LISTS:
        _VEH_LISTS[key] = build_bike(mi, color)
    return _VEH_LISTS[key]


_VEH_LISTS = {}


def draw_bike(mi, color, steer=0.0, spin=0.0, braking=False, roll=0.0, pitch=0.0, shadow=True, **kw):
    m = VEHICLES[mi]
    d = get_bike(mi, color)
    b, wb = m["bk"], m["wb"]
    if shadow:
        glCallList(get_shadow_list(mi))
    glPushMatrix()
    if roll:
        glRotatef(roll, 0, 0, 1)
    if pitch:
        glTranslatef(0, 0, -wb / 2)
        glRotatef(pitch, 1, 0, 0)
        glTranslatef(0, 0, wb / 2)
    glCallList(d["body"])
    # tail light
    glDisable(GL_LIGHTING)
    glColor3f(1.0, 0.12, 0.10) if braking else glColor3f(0.6, 0.04, 0.04)
    tx, ty, tz = d["tail"]
    bx(-0.07, ty - 0.03, tz - 0.03, 0.07, ty + 0.03, tz + 0.01)
    glEnable(GL_LIGHTING)
    wheel_at(0, b["rr"], -wb / 2, b["rr"], b["wr"], spin)
    glPushMatrix()
    glTranslatef(0, d["hy"], d["hz"])
    glRotatef(-math.degrees(steer) * 0.9, 0, math.cos(d["rake"]), -math.sin(d["rake"]))
    glTranslatef(0, -d["hy"], -d["hz"])
    glCallList(d["front"])
    wheel_at(0, b["rf"], wb / 2, b["rf"], b["wf"], spin)
    glPopMatrix()
    glPopMatrix()


# --------------------------------------------------------------------------- TRUCKS
def _truck_wheel_wells(m, hw):
    glColor3f(0.04, 0.04, 0.05)
    for (z, st_, dual) in m["ax"]:
        ww = m["ww"] * (2.2 if dual else 1.0)
        for sx in (-1, 1):
            bx(sx * (hw - 0.02 - ww / 2.0), m["wr"] * 1.2, z - m["wr"] * 1.15, sx * (hw + 0.01), m["wr"] * 2.1 + 0.05, z + m["wr"] * 1.15)


def _cab_glass(zf, y0, y1, ztop0, ztop1, hw, k0=0.93, k1=0.80):
    glColor3f(*COL_GLASS)
    m_chrome()
    loft([(zf, y0, hw * k0), (ztop0, y1, hw * k1), (ztop1, y1, hw * k1), (ztop1 - 0.25, y0, hw * k0)])
    m_paint()


def _lights(zf, y, hw, zr, ytail):
    for sx in (-1, 1):
        headlight_box(sx * hw * 0.72, y, zf + 0.0, 0.22, 0.10)
    glow_on((0.7, 0.03, 0.04))
    for sx in (-1, 1):
        bx(sx * hw * 0.8 - 0.14, ytail - 0.1, zr - 0.04, sx * hw * 0.8 + 0.14, ytail + 0.1, zr + 0.01)
    glow_off()


def _tire_marks_dummy():
    pass


def build_truck(mi, color):
    m = VEHICLES[mi]
    kind, L, W = m["kind"], m["L"], m["W"]
    hw, zf, zr = W / 2.0, L / 2.0, -L / 2.0
    paint, dark = color, COL_DARK
    white = (0.92, 0.93, 0.95)
    body = glGenLists(1)
    glNewList(body, GL_COMPILE)
    m_matte()
    glColor3f(0.10, 0.10, 0.11)
    yb = m["yb"]
    # chassis rails
    if kind != "monster":
        bx(-hw * 0.55, yb + 0.10, zr + 0.3, hw * 0.55, yb + 0.42, zf - 0.2)
    _truck_wheel_wells(m, hw) if kind not in ("monster",) else None
    m_paint()
    if kind == "pickup":
        glColor3f(*paint)
        loft([(zf, yb + 0.15, 0.94 * hw), (zf, 1.02, 0.94 * hw), (zf - 0.15, 1.18, hw), (1.30, 1.24, hw),
              (-0.65, 1.28, hw), (-0.65, yb + 0.15, hw)])
        _cab_glass(1.30, 1.24, 1.97, 0.78, -0.42, hw)
        glColor3f(*paint)
        bx(-0.82 * hw, 1.97, -0.42, 0.82 * hw, 2.02, 0.78)
        for sx in (-1, 1):                                              # bed walls
            bx(sx * (hw - 0.10), 1.0, zr, sx * hw, 1.46, -0.65)
        bx(-hw, 1.0, zr, hw, 1.46, zr + 0.10)
        bx(-hw, 1.0, -0.70, hw, 1.46, -0.62)
        glColor3f(0.10, 0.10, 0.11)
        bx(-hw + 0.1, 0.98, zr + 0.1, hw - 0.1, 1.04, -0.65)
        m_chrome()
        glColor3f(0.8, 0.8, 0.84)
        bx(-hw * 0.96, 0.42, zf - 0.02, hw * 0.96, 0.72, zf + 0.12)           # bumper
        for sx in (-0.7, 0.7):                                                # bull bar
            rod((sx, 0.72, zf + 0.08), (sx, 1.10, zf + 0.08), 0.04, 0.04, 8)
        rod((-0.7, 1.10, zf + 0.08), (0.7, 1.10, zf + 0.08), 0.04, 0.04, 8)
        rod((-0.6, 2.0, -0.62), (-0.6, 1.8, zr + 0.2), 0.035, 0.035, 8)       # roll bar
        rod((0.6, 2.0, -0.62), (0.6, 1.8, zr + 0.2), 0.035, 0.035, 8)
        rod((-0.6, 1.99, -0.62), (0.6, 1.99, -0.62), 0.035, 0.035, 8)
        m_matte()
        glow_on((1.0, 1.0, 0.9))
        bx(-0.6, 2.02, 0.55, 0.6, 2.10, 0.65)                                 # light bar
        glow_off()
        glColor3f(0.04, 0.04, 0.05)
        bx(-0.36 * hw, 0.72, zf - 0.02, 0.36 * hw, 0.98, zf + 0.04)
        _lights(zf, 0.92, hw, zr, 1.15)
    elif kind == "box":
        glColor3f(*paint)
        loft([(zf, yb + 0.15, 0.94 * hw), (zf, 1.35, 0.94 * hw), (zf - 0.15, 1.55, hw), (zf - 0.35, 2.55, 0.97 * hw),
              (2.30, 2.65, hw), (2.30, yb + 0.15, hw)])
        _cab_glass(zf - 0.1, 1.5, 2.50, zf - 0.3, 2.35, hw, 0.96, 0.9)
        glColor3f(*white)                                                      # cargo box
        bx(-hw, 1.00, zr, hw, 3.55, 2.18)
        glColor3f(*paint)
        bx(-hw - 0.01, 1.9, zr, hw + 0.01, 2.25, 2.18)                         # stripe
        glColor3f(0.55, 0.57, 0.60)
        for z in (zr + 1.0, zr + 2.3, zr + 3.6, zr + 4.9):                     # panel ribs
            bx(-hw - 0.015, 1.0, z - 0.02, hw + 0.015, 3.55, z + 0.02)
        bx(-hw * 0.9, 0.55, zr - 0.15, hw * 0.9, 0.85, zr)                     # step bumper
        glColor3f(0.1, 0.1, 0.11)
        bx(-hw + 0.1, 1.0, zr - 0.02, hw - 0.1, 3.45, zr + 0.01)
        glColor3f(0.85, 0.85, 0.88)
        bx(-hw + 0.1, 1.02, zr - 0.04, hw - 0.1, 3.43, zr - 0.0)
        glColor3f(0.04, 0.04, 0.05)
        bx(-0.4 * hw, 0.62, zf - 0.02, 0.4 * hw, 1.15, zf + 0.04)
        for sx in (-1, 1):
            bx(sx * hw + (0.05 if sx > 0 else -0.25), 1.7, zf - 0.7, sx * hw + (0.25 if sx > 0 else -0.05), 2.5, zf - 0.55)   # mirror
        _lights(zf, 1.05, hw, zr, 1.3)
    elif kind in ("semi", "tanker"):
        long = kind == "semi"
        cabz = 5.6 if long else 5.0
        glColor3f(*paint)
        hood_end = cabz + (1.5 if long else 0.6)
        loft([(zf if long else cabz + 0.5, yb + 0.1, 0.92 * hw), (zf if long else cabz + 0.5, 1.6, 0.92 * hw),
              (hood_end, 2.15, hw), (cabz, 2.2, hw), (cabz, yb + 0.1, hw)]) if long else None
        # cab + sleeper
        zc1 = 4.55 if long else 4.1
        zc0 = (zf - 2.3) if long else cabz
        glColor3f(*paint)
        loft([(cabz + 0.1, 1.25, hw), (cabz - 0.1, 3.35 if long else 3.0, 0.95 * hw), (zc1 - 0.1, 3.4 if long else 3.0, 0.95 * hw),
              (zc1 - 0.1, 1.25, hw)])
        glColor3f(*COL_GLASS)
        m_chrome()
        loft([(cabz + 0.0, 2.05, 0.97 * hw), (cabz - 0.35, 3.15 if long else 2.85, 0.9 * hw), (zc1 + 0.15, 3.15 if long else 2.85, 0.9 * hw),
              (zc1 + 0.15, 2.05, 0.97 * hw)])
        m_paint()
        glColor3f(*paint)
        if long:
            bx(-hw, 1.25, 2.9, hw, 3.45, zc1 - 0.1)                            # sleeper
            glColor3f(*shade(paint, 0.8))
            bx(-hw * 0.8, 3.45, 3.0, hw * 0.8, 3.95, zc1 + 0.4)               # roof deflector
            m_chrome()
            glColor3f(0.85, 0.85, 0.88)
            bx(-hw * 0.55, 0.95, zf - 0.02, hw * 0.55, 2.1, zf + 0.10)         # grille
            bx(-hw * 0.95, 0.45, zf - 0.05, hw * 0.95, 0.85, zf + 0.30)        # bumper
            for sx in (-1, 1):
                rod((sx * 1.05, 1.9, 3.35), (sx * 1.05, 4.2, 3.35), 0.10, 0.10, 12, True)   # stacks
                rod((sx * (hw + 0.05), 0.75, 5.0), (sx * (hw + 0.05), 0.75, 3.7), 0.30, 0.30, 14, True)   # tanks
            m_matte()
            glColor3f(0.1, 0.1, 0.1)
            bx(-0.7, 1.15, 1.7, 0.7, 1.28, 3.3)                                # fifth wheel
            # trailer
            glColor3f(*white)
            bx(-hw, 1.40, zr, hw, 4.05, 2.45)
            glColor3f(*paint)
            bx(-hw - 0.01, 2.3, zr, hw + 0.01, 3.1, 2.45)
            glColor3f(0.5, 0.52, 0.56)
            for z in range(-7, 2, 2):
                bx(-hw - 0.015, 1.4, z - 0.02, hw + 0.015, 4.05, z + 0.02)
            glColor3f(0.1, 0.1, 0.11)
            bx(-hw * 0.95, 0.55, zr - 0.1, hw * 0.95, 0.8, zr + 0.05)
            bx(-0.15, 0.5, 0.0, 0.15, 1.4, 0.1)
            bx(-1.0, 0.45, 0.2, 1.0, 0.55, 0.3)                                # landing gear
            _lights(zf, 0.95, hw, zr, 1.0)
        else:
            bx(-hw, 1.25, 2.8, hw, 3.0, cabz)
            glColor3f(*COL_GLASS)
            bx(-hw * 0.85, 2.0, cabz - 0.02, hw * 0.85, 2.8, cabz + 0.04)
            for sx in (-1, 1):
                bx(sx * hw - 0.02, 2.0, 3.2, sx * hw + 0.02, 2.8, cabz - 0.3)
            glColor3f(*paint)
            glColor3f(*paint)
            m_chrome()
            glColor3f(0.85, 0.85, 0.88)
            bx(-hw * 0.5, 0.95, zf - 0.02, hw * 0.5, 1.9, zf + 0.08)
            bx(-hw * 0.95, 0.45, zf - 0.05, hw * 0.95, 0.85, zf + 0.25)
            rod((hw - 0.05, 1.9, cabz - 1.1), (hw - 0.05, 4.1, cabz - 1.1), 0.10, 0.10, 12, True)
            m_paint()
            # tank
            glColor3f(*paint)
            tube([(-5.75, 0, 2.35, 0.45, 0.55), (-5.5, 0, 2.35, 1.0, 1.08), (-5.2, 0, 2.35, 1.14, 1.2), (2.2, 0, 2.35, 1.14, 1.2),
                  (2.5, 0, 2.35, 1.0, 1.08), (2.7, 0, 2.35, 0.5, 0.6)], 20)
            glColor3f(0.85, 0.12, 0.10)
            tube([(-2.3, 0, 2.35, 1.16, 1.22), (-0.7, 0, 2.35, 1.16, 1.22)], 20, False, False)
            m_matte()
            glColor3f(0.12, 0.12, 0.13)
            bx(-0.3, 3.5, -5.2, 0.3, 3.57, 2.2)
            m_chrome()
            glColor3f(0.8, 0.8, 0.84)
            for z in (1.2, -1.2, -3.6):
                rod((0, 3.5, z), (0, 3.85, z), 0.28, 0.24, 14, True)
            m_matte()
            glColor3f(0.1, 0.1, 0.11)
            bx(-hw * 0.9, 0.55, zr - 0.1, hw * 0.9, 0.8, zr + 0.05)
            bx(-hw * 0.5, 0.95, 2.0, hw * 0.5, 1.15, 3.1)
            glColor3f(1.0, 0.55, 0.05)
            _lights(zf, 1.0, hw, zr, 1.0)
        glColor3f(0.04, 0.04, 0.05)
        for sx in (-1, 1):
            glow_on((1.0, 0.98, 0.85))
            bx(sx * hw * 0.8 - 0.22, 1.2, zf + 0.0, sx * hw * 0.8 + 0.22, 1.5, zf + 0.1) if long else bx(sx * hw * 0.75 - 0.2, 1.3, zf, sx * hw * 0.75 + 0.2, 1.55, zf + 0.1)
            glow_off()
    elif kind == "dump":
        zc = zf - 2.0
        glColor3f(*paint)
        loft([(zf, yb + 0.2, 0.93 * hw), (zf, 1.9, 0.93 * hw), (zc + 0.3, 2.1, hw), (zc - 0.5, 2.15, hw), (zc - 0.5, yb + 0.2, hw)])
        loft([(zc + 0.3, 2.05, hw), (zc, 3.45, 0.95 * hw), (zc - 1.7, 3.45, 0.95 * hw), (zc - 1.7, 2.05, hw)])
        glColor3f(*COL_GLASS)
        m_chrome()
        loft([(zc + 0.2, 2.45, 0.97 * hw), (zc - 0.05, 3.3, 0.88 * hw), (zc - 1.0, 3.3, 0.88 * hw), (zc - 1.0, 2.45, 0.97 * hw)])
        m_paint()
        glColor3f(*shade(paint, 0.75))
        bx(-hw, 3.45, zc - 1.8, hw, 3.60, zc + 0.3)
        m_chrome()
        glColor3f(0.8, 0.8, 0.84)
        bx(-hw * 0.95, 0.60, zf - 0.02, hw * 0.95, 0.95, zf + 0.22)
        m_matte()
        glColor3f(0.05, 0.05, 0.06)
        bx(-0.4 * hw, 1.0, zf - 0.02, 0.4 * hw, 1.7, zf + 0.04)
        _lights(zf, 1.45, hw, zr, 1.2)
        for sx in (-1, 1):
            rod((sx * (hw + 0.02), 2.2, zc - 1.0), (sx * (hw + 0.02), 3.2, zc - 1.0), 0.04, 0.04, 6)
        glColor3f(0.15, 0.15, 0.16)
        bx(-0.9, 1.4, zr + 0.3, 0.9, 1.7, -2.0)
    elif kind == "monster":
        zb = 0.3
        glColor3f(*paint)
        loft([(zf, 1.65, 0.93 * hw * 0.6), (zf, 2.35, 0.93 * hw * 0.6), (zf - 0.3, 2.6, hw * 0.6), (1.0, 2.7, hw * 0.6),
              (-0.8, 2.75, hw * 0.6), (-0.8, 1.65, hw * 0.6)])
        _cab_glass(1.0, 2.7, 3.45, 0.4, -0.55, hw * 0.6, 0.97, 0.88)
        glColor3f(*paint)
        bx(-hw * 0.5, 3.45, -0.55, hw * 0.5, 3.52, 0.4)
        bx(-hw * 0.6, 1.65, zr + 0.5, hw * 0.6, 2.75, -0.8)
        glColor3f(0.1, 0.1, 0.11)
        bx(-0.8, 1.2, zr + 0.2, 0.8, 1.5, zf - 0.2)
        m_chrome()
        glColor3f(0.85, 0.85, 0.88)
        bx(-0.5, 2.7, 1.5, 0.5, 3.0, 2.2)                                      # blower
        for sx in (-0.3, 0.3):
            rod((sx, 3.0, 1.6), (sx, 3.25, 1.6), 0.12, 0.10, 10, True)
            rod((sx, 3.0, 2.1), (sx, 3.25, 2.1), 0.12, 0.10, 10, True)
        for sx in (-1, 1):
            rod((sx * 0.7, 2.7, zr + 0.35), (sx * 0.7, 4.0, zr + 0.35), 0.09, 0.09, 10, True)   # exhausts
        bx(-hw * 0.5, 1.4, zf - 0.02, hw * 0.5, 1.75, zf + 0.12)
        m_matte()
        # axles + shocks
        for (z, st_, dual) in m["ax"]:
            glColor3f(0.15, 0.15, 0.16)
            rod((-hw + 0.3, m["wr"], z), (hw - 0.3, m["wr"], z), 0.16, 0.16, 10, True)
            glColor3f(1.0, 0.8, 0.1)
            for sx in (-1, 1):
                rod((sx * 0.9, m["wr"] + 0.2, z - 0.25), (sx * 0.8, 1.55, z - 0.1), 0.10, 0.10, 10, True)
                rod((sx * 0.9, m["wr"] + 0.2, z + 0.25), (sx * 0.8, 1.55, z + 0.1), 0.10, 0.10, 10, True)
        glow_on((1.0, 0.95, 0.8))
        for sx in (-1, 1):
            bx(sx * 0.55 - 0.18, 2.15, zf - 0.01, sx * 0.55 + 0.18, 2.35, zf + 0.05)
        glow_off()
    else:  # fire engine
        zc = zf - 2.2
        glColor3f(*paint)
        loft([(zf, yb + 0.2, 0.95 * hw), (zf, 2.0, 0.95 * hw), (zf - 0.1, 2.15, hw), (zc - 0.5, 2.2, hw), (zc - 0.5, yb + 0.2, hw)])
        loft([(zf - 0.05, 2.1, hw), (zf - 0.25, 3.2, 0.97 * hw), (zc - 0.6, 3.2, 0.97 * hw), (zc - 0.6, 2.1, hw)])
        glColor3f(*COL_GLASS)
        m_chrome()
        loft([(zf - 0.02, 2.3, hw * 1.0), (zf - 0.3, 3.05, 0.93 * hw), (zc - 0.4, 3.05, 0.93 * hw), (zc - 0.4, 2.3, hw * 1.0)])
        m_paint()
        glColor3f(*paint)
        bx(-hw, 0.85, zr, hw, 3.0, zc - 0.55)                                  # rear body
        glColor3f(0.95, 0.95, 0.95)
        bx(-hw - 0.01, 1.7, zr, hw + 0.01, 1.9, zf - 0.1)                      # stripe
        glColor3f(0.55, 0.56, 0.6)
        for k in range(4):                                                     # roller doors
            z0 = zr + 0.45 + k * 1.2
            bx(-hw - 0.015, 1.0, z0, hw + 0.015, 1.55, z0 + 0.95)
            bx(-hw - 0.015, 2.1, z0, hw + 0.015, 2.75, z0 + 0.95)
        m_chrome()
        glColor3f(0.85, 0.85, 0.88)
        bx(-hw * 0.95, 0.55, zf - 0.02, hw * 0.95, 0.9, zf + 0.25)
        for sx in (-1, 1):                                                     # ladder rails + rungs
            rod((sx * 0.38, 3.2, zr + 0.2), (sx * 0.38, 3.2, zc + 0.8), 0.045, 0.045, 8)
        for z in [zr + 0.3 + 0.45 * i for i in range(int((zc + 0.7 - zr) / 0.45))]:
            rod((-0.38, 3.2, z), (0.38, 3.2, z), 0.03, 0.03, 6)
        rod((0, 3.05, zc - 0.7), (0, 3.45, zc + 0.3), 0.07, 0.07, 8)            # water cannon
        m_matte()
        glColor3f(0.1, 0.1, 0.11)
        bx(-hw * 0.95, 0.55, zr - 0.1, hw * 0.95, 0.85, zr + 0.05)
        glow_on((1.0, 0.1, 0.08))
        bx(-hw * 0.7, 3.2, zf - 0.7, 0.0, 3.4, zf - 0.45)
        glow_on((0.2, 0.4, 1.0))
        bx(0.0, 3.2, zf - 0.7, hw * 0.7, 3.4, zf - 0.45)
        glow_off()
        glColor3f(0.04, 0.04, 0.05)
        bx(-hw * 0.5, 1.0, zf - 0.02, hw * 0.5, 1.8, zf + 0.04)
        _lights(zf, 1.35, hw, zr, 1.4)
    glEndList()
    extra = None
    if kind == "dump":                                                         # tipping bed
        zc = zf - 2.0
        extra = glGenLists(1)
        glNewList(extra, GL_COMPILE)
        m_paint()
        glColor3f(*mixc(paint, (0.5, 0.5, 0.5), 0.5))
        loft([(zc - 1.9, 1.75, 0.98 * hw), (zc - 1.9, 3.35, 0.98 * hw), (zr, 3.75, hw), (zr, 1.75, hw)])
        glColor3f(*shade(paint, 0.85))
        for sx in (-1, 1):
            bx(sx * hw - 0.05, 3.35, zr, sx * hw + 0.05, 3.85, zc - 1.9)
        glColor3f(0.45, 0.38, 0.30)
        m_matte()
        ell(0, 3.8, zr + 3.0, hw * 0.8, 0.55, 3.2, 12, 8)
        glEndList()
    return dict(body=body, extra=extra)


def get_truck(mi, color):
    key = ("truck", mi, color)
    if key not in _VEH_LISTS:
        _VEH_LISTS[key] = build_truck(mi, color)
    return _VEH_LISTS[key]


def draw_truck(mi, color, steer=0.0, spin=0.0, braking=False, roll=0.0, pitch=0.0, shadow=True, aux=0.0):
    m = VEHICLES[mi]
    d = get_truck(mi, color)
    if shadow:
        glCallList(get_shadow_list(mi))
    glPushMatrix()
    glTranslatef(0, 0.6, 0)
    if roll:
        glRotatef(roll, 0, 0, 1)
    if pitch:
        glRotatef(pitch, 1, 0, 0)
    glTranslatef(0, -0.6, 0)
    glCallList(d["body"])
    if d["extra"]:
        hz = -m["L"] / 2 + 0.2
        glPushMatrix()
        glTranslatef(0, 1.75, hz)
        glRotatef(-clamp(aux, 0, 1) * 48.0, 1, 0, 0)
        glTranslatef(0, -1.75, -hz)
        glCallList(d["extra"])
        glPopMatrix()
    hw = m["W"] / 2.0
    wr, ww = m["wr"], m["ww"]
    for (z, st_, dual) in m["ax"]:
        for sx in (1, -1):
            if dual:
                offs = (hw - ww * 0.55, hw - ww * 1.65)
            else:
                offs = (hw - ww * 0.35,)
            for o in offs:
                glPushMatrix()
                glTranslatef(sx * o, wr, z)
                if st_:
                    glRotatef(-math.degrees(steer), 0, 1, 0)
                glRotatef(90, 0, 1, 0)
                glRotatef(spin, 0, 0, 1)
                glScalef(wr, wr, ww)
                glCallList(LISTS["wheel"])
                glPopMatrix()
    glPopMatrix()


# --------------------------------------------------------------------------- AIRPLANES
def _hstab(x1, z_le, z_te, y, zt_le=None, zt_te=None, t=0.08):
    zt_le = z_le - 0.3 if zt_le is None else zt_le
    zt_te = z_te - 0.1 if zt_te is None else zt_te
    for sx in (-1, 1):
        wing(sx * 0.15, sx * x1, z_le, z_te, zt_le, zt_te, y, t, y, t * 0.5)


def _fin(y0, y1, z_front0, z_front1, z_back, t=0.05, x=0.0):
    prism_yz([(y0, z_front0), (y1, z_front1), (y1, z_back), (y0, z_back)], x - t, x + t)


def _glass():
    m_chrome()
    glColor3f(0.08, 0.12, 0.18)


def build_plane(mi, color):
    m = VEHICLES[mi]
    kind = m["kind"]
    paint = color
    trim = mixc(color, (0.1, 0.1, 0.12), 0.65)
    light = mixc(color, (1, 1, 1), 0.5)
    dark = COL_DARK
    metal = (0.7, 0.72, 0.76)
    wheels, props, struts = [], [], []
    body = glGenLists(1)
    glNewList(body, GL_COMPILE)
    m_paint()
    glColor3f(*paint)
    if kind in ("cessna", "bush"):
        dy = 0.0 if kind == "cessna" else 0.5
        s = 1.0 if kind == "cessna" else 1.1
        secs = [(-4.1 * s, 0, 1.55 + dy, .04, .06), (-3.3 * s, 0, 1.5 + dy, .12, .17), (-1.5 * s, 0, 1.42 + dy, .32, .42),
                (0, 0, 1.35 + dy, .52 * s, .62 * s), (1.2 * s, 0, 1.33 + dy, .55 * s, .65 * s), (2.0 * s, 0, 1.28 + dy, .48, .55),
                (3.0 * s, 0, 1.25 + dy, .46, .5), (3.4 * s, 0, 1.25 + dy, .42, .45), (4.0 * s, 0, 1.25 + dy, .40, .42),
                (4.12 * s, 0, 1.25 + dy, .10, .10)]
        tube(secs, 16)
        glColor3f(*trim)
        tube([(-1.0, 0, 1.2 + dy, .525 * s, .30), (2.4 * s, 0, 1.2 + dy, .50 * s, .28)], 16, False, False)
        _glass()
        ell(0, 1.85 + dy, 0.9, .46, .30, 1.0)
        for sx in (-1, 1):
            bx(sx * 0.53 * s - 0.02, 1.55 + dy, -0.6, sx * 0.53 * s + 0.02, 1.98 + dy, 1.3)
        m_paint()
        glColor3f(*light)
        yw = 2.05 + dy + (0.1 if kind == "cessna" else 0.15)
        for sx in (-1, 1):
            wing(sx * 0.4, sx * (5.5 if kind == "cessna" else 6.2), 1.55, -0.05, 1.25, 0.15, yw, 0.18, yw + 0.05, 0.08)
            glColor3f(*trim)
            bx(sx * (5.4 if kind == "cessna" else 6.1) - 0.1, yw - 0.05, 1.22, sx * (5.52 if kind == "cessna" else 6.22) + 0.02, yw + 0.1, 0.18)
            glColor3f(*light)
        glColor3f(*paint)
        _hstab(1.9, -3.4 * s, -4.05 * s, 1.45 + dy)
        _fin(1.45 + dy, 3.0 + dy, -3.0 * s, -3.9 * s, -4.2 * s)
        glColor3f(*trim)
        _fin(2.5 + dy, 3.0 + dy, -3.5 * s, -3.9 * s, -4.2 * s, 0.056)
        m_chrome()
        glColor3f(0.8, 0.8, 0.84)
        for sx in (-1, 1):
            rod((sx * 0.5, 1.0 + dy, 0.6), (sx * 3.0, 2.1 + dy, 0.55), 0.04, 0.04, 6)
            rod((sx * 0.5, 1.0 + dy, 0.8), (sx * 3.0, 2.1 + dy, 0.75), 0.03, 0.03, 6)
        m_matte()
        glColor3f(*dark)
        ell(0, 1.25 + dy, 4.0 * s, 0.30, 0.30, 0.18)
        glColor3f(0.9, 0.9, 0.92)
        ell(0, 1.25 + dy, 4.12 * s, 0.16, 0.16, 0.22)
        props.append((0.0, 1.25 + dy, 4.28 * s, 1.0 if kind == "cessna" else 1.15, 2 if kind == "cessna" else 3))
        glow_on((0.2, 1.0, 0.3)); bx(-5.5 - 0.0, yw, 0.4, -5.6, yw + 0.06, 0.6) if kind == "cessna" else None
        glow_on((1.0, 0.1, 0.1)); bx(5.5, yw, 0.4, 5.6, yw + 0.06, 0.6) if kind == "cessna" else None
        glow_off()
        if kind == "bush":                                                  # amphibious floats
            m_paint()
            glColor3f(*trim)
            for sx in (-1, 1):
                x = sx * 1.55
                tube([(-3.8, x, 0.62, .05, .05), (-3.2, x, .62, .26, .26), (-1.2, x, .62, .36, .32), (2.0, x, .62, .36, .32),
                      (3.5, x, .64, .22, .2), (4.0, x, .68, .05, .05)], 12)
                rod((sx * 0.35, 1.15 + dy, 1.2), (x, 0.8, 1.6), 0.05, 0.05, 6)
                rod((sx * 0.35, 1.15 + dy, -0.5), (x, 0.8, -0.8), 0.05, 0.05, 6)
                rod((x, 0.8, 1.6), (x, 0.8, -0.8), 0.04, 0.04, 6)
            gz = (1.7, -1.0)
            for sx in (-1, 1):
                for z in gz:
                    wheels.append((sx * 1.55, z, 0.22, 0.12))
        else:
            gz = (2.0, -0.4)
            m_chrome()
            glColor3f(*metal)
            rod((0, 1.0, 2.0), (0, 0.22, 2.0), 0.045, 0.045, 8)
            wheels.append((0.0, 2.0, 0.22, 0.12))
            for sx in (-1, 1):
                rod((sx * 0.45, 1.0, -0.2), (sx * 1.15, 0.24, -0.4), 0.05, 0.04, 8)
                wheels.append((sx * 1.15, -0.4, 0.22, 0.12))
    elif kind == "biplane":
        tube([(-3.4, 0, 1.15, .04, .08), (-2.2, 0, 1.1, .14, .2), (-0.5, 0, 1.1, .32, .36), (0.6, 0, 1.1, .40, .42),
              (1.8, 0, 1.1, .42, .44), (2.2, 0, 1.1, .42, .44)], 14)
        m_chrome()
        glColor3f(*trim)
        rod((0, 1.1, 2.2), (0, 1.1, 3.05), 0.52, 0.52, 18, True)
        for k in range(9):
            a = k * 2 * math.pi / 9
            ell(math.cos(a) * 0.5, 1.1 + math.sin(a) * 0.5, 2.8, 0.1, 0.1, 0.16, 8, 6)
        m_paint()
        glColor3f(*light)
        for (y, sg) in ((0.78, 0.0), (2.05, 0.2)):
            for sx in (-1, 1):
                wing(sx * 0.35, sx * 4.3, 1.1 + sg, -0.25 + sg, 0.95 + sg, -0.35 + sg, y, 0.11, y, 0.07)
        glColor3f(*paint)
        for sx in (-1, 1):
            bx(sx * 4.3 - 0.04, 0.72, 0.9, sx * 4.3 + 0.04, 2.1, 1.05) if False else None
        _hstab(1.9, -2.7, -3.4, 1.15)
        _fin(1.15, 2.1, -2.5, -3.2, -3.5)
        m_chrome()
        glColor3f(0.8, 0.8, 0.84)
        for sx in (-1, 1):
            for x in (1.6, 3.4):
                rod((sx * x, 0.78, 0.65), (sx * x, 2.05, 0.9), 0.035, 0.035, 6)
                rod((sx * x, 0.78, -0.1), (sx * x, 2.05, 0.15), 0.035, 0.035, 6)
            rod((sx * 0.35, 1.45, 0.45), (sx * 0.5, 2.1, 0.7), 0.03, 0.03, 6)
        m_matte()
        glColor3f(0.04, 0.04, 0.05)
        ell(0, 1.5, 0.35, 0.3, 0.12, 0.45)
        ell(0, 1.5, -0.8, 0.3, 0.12, 0.45)
        glColor3f(*mixc(paint, (0.95, 0.9, 0.7), 0.7))
        ell(0, 1.62, 0.35, 0.13, 0.14, 0.15)
        ell(0, 1.62, -0.8, 0.13, 0.14, 0.15)
        glColor3f(0.9, 0.9, 0.9)
        bx(-0.1, 1.5, 1.0, 0.1, 1.7, 1.04)
        props.append((0.0, 1.1, 3.12, 1.05, 2))
        m_chrome()
        glColor3f(*metal)
        for sx in (-1, 1):
            rod((sx * 0.3, 0.85, 1.0), (sx * 0.85, 0.26, 0.95), 0.045, 0.04, 6)
            rod((sx * 0.3, 0.85, 0.7), (sx * 0.85, 0.26, 0.95), 0.04, 0.04, 6)
            wheels.append((sx * 0.85, 0.95, 0.26, 0.10))
        rod((0, 1.1, -3.1), (0, 0.12, -3.0), 0.03, 0.03, 6)
        wheels.append((0.0, -3.0, 0.11, 0.06))
    elif kind == "racer":
        tube([(-3.0, 0, 1.0, .04, .06), (-1.8, 0, 1.0, .12, .16), (-0.3, 0, 1.0, .34, .40), (0.8, 0, 1.0, .42, .46),
              (1.8, 0, 1.0, .40, .42), (2.6, 0, 1.0, .30, .30), (3.0, 0, 1.0, .25, .25)], 16)
        glColor3f(*trim)
        tube([(-2.8, 0, 0.95, .06, .07), (-0.3, 0, 0.9, .35, .3), (2.6, 0, 0.9, .31, .27)], 16, False, False)
        m_chrome()
        glColor3f(0.08, 0.12, 0.18)
        ell(0, 1.38, 0.1, 0.26, 0.28, 0.85)
        m_paint()
        glColor3f(*light)
        for sx in (-1, 1):
            wing(sx * 0.3, sx * 3.4, 1.0, -0.5, 0.55, -0.15, 0.85, 0.15, 0.9, 0.06)
            glColor3f(*trim)
            bx(sx * 3.2 - 0.05, 0.84, 0.5, sx * 3.42, 0.95, -0.12)
            glColor3f(*light)
        glColor3f(*paint)
        _hstab(1.7, -2.4, -3.0, 1.0)
        _fin(1.0, 2.4, -2.2, -2.9, -3.1)
        m_matte()
        glColor3f(*dark)
        ell(0, 1.0, 2.95, 0.27, 0.27, 0.15)
        glColor3f(0.95, 0.95, 0.2)
        ell(0, 1.0, 3.1, 0.15, 0.15, 0.24)
        props.append((0.0, 1.0, 3.25, 0.85, 3))
        m_chrome()
        glColor3f(*metal)
        for sx in (-1, 1):
            rod((sx * 0.3, 0.8, 0.3), (sx * 0.7, 0.22, 0.3), 0.04, 0.04, 6)
            wheels.append((sx * 0.7, 0.3, 0.2, 0.09))
        rod((0, 0.9, -2.6), (0, 0.12, -2.6), 0.03, 0.03, 6)
        wheels.append((0.0, -2.6, 0.11, 0.06))
    elif kind == "fighter":
        tube([(-7.5, 0, 1.5, .02, .02), (-6.8, 0, 1.5, .26, .26), (-3.0, 0, 1.5, .6, .62), (0, 0, 1.5, .62, .68),
              (3.0, 0, 1.5, .52, .52), (5.4, 0, 1.5, .30, .30), (7.5, 0, 1.5, .03, .03)][::-1] if False else
             [(-7.4, 0, 1.5, .5, .5), (-6.0, 0, 1.5, .6, .62), (-3, 0, 1.5, .7, .72), (0, 0, 1.55, .62, .68),
              (3, 0, 1.5, .5, .5), (5.6, 0, 1.5, .28, .28), (7.5, 0, 1.5, .03, .03)], 16)
        glColor3f(*trim)
        bx(-0.5, 0.55, 1.0, 0.5, 1.1, 3.6)
        tube([(-6.4, 0, 1.5, .52, .53), (-7.4, 0, 1.5, .5, .5)], 16, False, False)
        glColor3f(0.02, 0.02, 0.03)
        bx(-0.4, 0.62, 3.58, 0.4, 1.05, 3.66)
        _glass()
        ell(0, 2.05, 3.5, 0.36, 0.34, 1.3)
        m_paint()
        glColor3f(*paint)
        for sx in (-1, 1):
            wing(sx * 0.5, sx * 4.9, 1.0, -4.6, -2.6, -4.3, 1.4, 0.2, 1.4, 0.07)
            wing(sx * 0.6, sx * 2.7, -4.9, -7.0, -6.3, -7.2, 1.4, 0.12, 1.4, 0.06)
            glColor3f(0.85, 0.85, 0.88)
            rod((sx * 4.95, 1.38, -2.4), (sx * 4.95, 1.38, 0.5), 0.10, 0.10, 8)
            rod((sx * 4.95, 1.38, 0.5), (sx * 4.95, 1.38, 1.0), 0.10, 0.02, 8)
            bx(sx * 4.95 - 0.28, 1.36, -2.4, sx * 4.95 + 0.28, 1.40, -2.1)
            glColor3f(*paint)
            rod((sx * 0.95, 0.75, -0.6), (sx * 1.1, 0.75, -3.0), 0.0, 0.0) if False else None
        _fin(1.9, 4.3, -3.6, -6.2, -7.0, 0.06)
        m_matte()
        glColor3f(0.15, 0.15, 0.17)
        rod((0, 1.5, -7.4), (0, 1.5, -7.85), 0.60, 0.52, 18, True)
        m_chrome()
        glColor3f(*metal)
        rod((0, 1.1, 4.6), (0, 0.3, 4.6), 0.06, 0.06, 8)
        wheels.append((0.0, 4.6, 0.3, 0.14))
        for sx in (-1, 1):
            rod((sx * 0.5, 1.2, -0.6), (sx * 1.15, 0.3, -0.6), 0.07, 0.06, 8)
            wheels.append((sx * 1.15, -0.6, 0.3, 0.16))
    elif kind == "airliner":
        tube([(-9.2, 0, 2.3, .15, .15), (-7.5, 0, 2.45, .5, .6), (-5.5, 0, 2.5, 1.0, 1.1), (-2.0, 0, 2.45, 1.5, 1.55),
              (5.0, 0, 2.45, 1.5, 1.55), (7.0, 0, 2.4, 1.2, 1.25), (8.6, 0, 2.3, .7, .7), (9.25, 0, 2.25, .15, .15)], 20)
        glColor3f(*trim)
        tube([(-4.0, 0, 2.45, 1.505, 1.2), (6.0, 0, 2.45, 1.45, 1.15)], 20, False, False) if False else None
        glColor3f(*mixc(paint, (0.1, 0.2, 0.5), 0.8))
        bx(-1.52, 2.05, -4.0, 1.52, 2.35, 7.0)
        m_chrome()
        glColor3f(0.05, 0.08, 0.12)
        for sx in (-1, 1):
            for z in [-3.6 + 0.65 * k for k in range(15)]:
                bx(sx * 1.505 - 0.02, 2.75, z, sx * 1.505 + 0.02, 2.98, z + 0.35)
            bx(sx * 1.3 - 0.02, 3.05, 7.3, sx * 1.3 + 0.02, 3.3, 7.8)
        ell(0, 3.2, 8.3, 0.55, 0.25, 0.4)
        m_paint()
        glColor3f(*light)
        for sx in (-1, 1):
            wing(sx * 1.2, sx * 9.0, 2.2, -2.4, -2.6, -3.9, 1.7, 0.5, 2.0, 0.12)
            glColor3f(*paint)
            prism_yz([(2.0, -2.6), (3.2, -3.5), (3.2, -3.9), (2.0, -3.9)], sx * 9.0 - 0.05, sx * 9.0 + 0.05)
            glColor3f(*light)
            wing(sx * 0.3, sx * 4.4, -7.0, -9.0, -8.7, -9.4, 2.95, 0.18, 3.1, 0.1)
            glColor3f(0.78, 0.8, 0.84)
            x = sx * 3.9
            tube([(-1.3, x, 1.0, .42, .42), (0.0, x, 1.0, .72, .72), (1.9, x, 1.0, .70, .70), (2.3, x, 1.0, .62, .62)], 18)
            glColor3f(0.04, 0.04, 0.05)
            glNormal3f(0, 0, 1)
            rod((x, 1.0, 2.31), (x, 1.0, 2.32), 0.50, 0.50, 18, True)
            glColor3f(0.7, 0.7, 0.72)
            rod((x, 1.0, 2.32), (x, 1.0, 2.34), 0.18, 0.18, 12, True)
            glColor3f(*light)
            bx(x - 0.07, 1.4, 0.2, x + 0.07, 1.75, 1.6)
        glColor3f(*paint)
        _fin(3.4, 7.6, -6.0, -9.0, -9.6, 0.09)
        glColor3f(*trim)
        _fin(5.9, 7.6, -7.9, -9.0, -9.6, 0.095)
        m_chrome()
        glColor3f(*metal)
        rod((0, 1.4, 6.0), (0, 0.4, 6.0), 0.08, 0.08, 8)
        wheels.append((-0.13, 6.0, 0.4, 0.2)); wheels.append((0.13, 6.0, 0.4, 0.2))
        for sx in (-1, 1):
            rod((sx * 1.9, 1.7, -1.2), (sx * 1.9, 0.4, -1.2), 0.1, 0.09, 8)
            rod((sx * 1.9, 0.4, -1.6), (sx * 1.9, 0.4, -0.8), 0.05, 0.05, 6)
            wheels.append((sx * 1.9 - 0.15, -1.6, 0.4, 0.2)); wheels.append((sx * 1.9 + 0.15, -1.6, 0.4, 0.2))
            wheels.append((sx * 1.9 - 0.15, -0.8, 0.4, 0.2)); wheels.append((sx * 1.9 + 0.15, -0.8, 0.4, 0.2))
    else:  # stealth flying wing
        glColor3f(*paint)
        yb_, yt_ = 0.85, 1.2
        prism_xz([(-1.2, 3.0), (0, 4.75), (1.2, 3.0), (1.6, -3.0), (0, -3.8), (-1.6, -3.0)], yb_ - 0.05, yt_ + 0.15)
        for sx in (-1, 1):
            prism_xz([(sx * 1.0, 3.2), (sx * 11.0, -3.4), (sx * 9.0, -4.0), (sx * 1.6, -3.0)], yb_ + 0.05, yt_ - 0.05)
            prism_xz([(sx * 1.6, -3.0), (sx * 5.0, -3.6), (sx * 3.2, -4.75)], yb_ + 0.05, yt_ - 0.05)
        m_chrome()
        glColor3f(0.04, 0.05, 0.08)
        for sx in (-1, 1):
            ell(sx * 0.35, 1.38, 3.1, 0.3, 0.12, 0.55)
        m_matte()
        glColor3f(0.02, 0.02, 0.03)
        for sx in (-1, 1):
            bx(sx * 1.1 - 0.35, 1.3, 1.2, sx * 1.1 + 0.35, 1.37, 2.4)
            bx(sx * 1.0 - 0.4, 0.95, -3.62, sx * 1.0 + 0.4, 1.12, -3.52)
        m_chrome()
        glColor3f(*metal)
        rod((0, 1.0, 2.8), (0, 0.28, 2.8), 0.05, 0.05, 8)
        wheels.append((0.0, 2.8, 0.28, 0.14))
        for sx in (-1, 1):
            rod((sx * 1.6, 1.0, -1.0), (sx * 1.6, 0.28, -1.0), 0.06, 0.06, 8)
            wheels.append((sx * 1.6, -1.0, 0.28, 0.15))
    glEndList()
    return dict(body=body, wheels=wheels, props=props)


def get_plane(mi, color):
    key = ("plane", mi, color)
    if key not in _VEH_LISTS:
        _VEH_LISTS[key] = build_plane(mi, color)
    return _VEH_LISTS[key]


def draw_plane(mi, color, steer=0.0, spin=0.0, braking=False, roll=0.0, pitch=0.0, shadow=True,
               prop=0.0, burn=0.0, gear=1.0):
    m = VEHICLES[mi]
    d = get_plane(mi, color)
    if shadow:
        glCallList(get_shadow_list(mi))
    glPushMatrix()
    if roll:
        glRotatef(roll, 0, 0, 1)
    if pitch:
        glRotatef(pitch, 1, 0, 0)
    glCallList(d["body"])
    glDisable(GL_LIGHTING)
    for (x, y, z, R, nb) in d["props"]:                      # propellers
        glPushMatrix()
        glTranslatef(x, y, z)
        glRotatef(prop, 0, 0, 1)
        glColor3f(0.08, 0.08, 0.09)
        for k in range(nb):
            glPushMatrix()
            glRotatef(360.0 * k / nb, 0, 0, 1)
            bx(-0.07, 0.12, -0.012, 0.07, R, 0.012)
            glColor3f(0.95, 0.8, 0.1)
            bx(-0.07, R - 0.18, -0.013, 0.07, R, 0.013)
            glColor3f(0.08, 0.08, 0.09)
            glPopMatrix()
        glEnable(GL_BLEND)
        glBlendFunc(GL_SRC_ALPHA, GL_ONE_MINUS_SRC_ALPHA)
        glDepthMask(GL_FALSE)
        glColor4f(0.85, 0.85, 0.9, 0.16 + 0.12 * clamp(burn, 0, 1))
        gluDisk(vquad(), 0.0, R, 24, 1)
        glDepthMask(GL_TRUE)
        glDisable(GL_BLEND)
        glPopMatrix()
    for (x, y, z, r) in m.get("noz", []):                    # jet exhaust glow
        a = 0.35 + 0.65 * clamp(burn, 0, 1)
        glEnable(GL_BLEND)
        glBlendFunc(GL_SRC_ALPHA, GL_ONE)
        glDepthMask(GL_FALSE)
        glPushMatrix()
        glTranslatef(x, y, z)
        glRotatef(180, 0, 1, 0)
        ln = 0.8 + 3.8 * clamp(burn, 0, 1) ** 1.3
        glColor4f(1.0, 0.55, 0.15, 0.55 * a)
        gluCylinder(vquad(), r * 0.8, 0.02, ln, 12, 1)
        glColor4f(0.5, 0.7, 1.0, 0.8 * a)
        gluCylinder(vquad(), r * 0.45, 0.01, ln * 0.55, 12, 1)
        glPopMatrix()
        glDepthMask(GL_TRUE)
        glDisable(GL_BLEND)
    glEnable(GL_LIGHTING)
    for (x, z, r, w) in d["wheels"]:                         # landing gear wheels
        wheel_at(x, r, z, r, w, spin)
    glPopMatrix()


# --------------------------------------------------------------------------- shadows + dispatch
def get_shadow_list(mi):
    if mi not in _SHADOW_LISTS:
        m = VEHICLES[mi]
        rects = m.get("shadow")
        if not rects:
            hw, zf = m["W"] / 2.0 + 0.15, m["L"] / 2.0 + 0.15
            if m["cat"] == "bike":
                hw = 0.45
            rects = [(hw, -zf, zf)]
            if m["cat"] == "plane":
                Lh = m["L"] / 2.0
                rects = [(0.7, -Lh, Lh), (m["W"] / 2.0 * 0.95, -0.25 * m["L"], 0.12 * m["L"]), (m["W"] * 0.17, -0.48 * m["L"], -0.32 * m["L"])]
        lst = glGenLists(1)
        glNewList(lst, GL_COMPILE)
        glDisable(GL_LIGHTING)
        glEnable(GL_BLEND)
        glBlendFunc(GL_SRC_ALPHA, GL_ONE_MINUS_SRC_ALPHA)
        glDepthMask(GL_FALSE)
        glEnable(GL_POLYGON_OFFSET_FILL)
        glPolygonOffset(-2.0, -2.0)
        glColor4f(0, 0, 0, 0.38)
        glBegin(GL_QUADS)
        for (hw, z0, z1) in rects:
            glVertex3f(-hw, 0.03, z0); glVertex3f(hw, 0.03, z0); glVertex3f(hw, 0.03, z1); glVertex3f(-hw, 0.03, z1)
        glEnd()
        glDisable(GL_POLYGON_OFFSET_FILL)
        glDepthMask(GL_TRUE)
        glDisable(GL_BLEND)
        glEnable(GL_LIGHTING)
        glEndList()
        _SHADOW_LISTS[mi] = lst
    return _SHADOW_LISTS[mi]


def draw_vehicle(mi, color, steer=0.0, spin=0.0, braking=False, roll=0.0, pitch=0.0, shadow=True,
                 prop=0.0, aux=0.0, burn=0.0, gear=1.0):
    """Draw any vehicle at the current matrix origin (it faces +Z)."""
    cat = VEHICLES[mi]["cat"]
    if cat == "car":
        draw_car(mi, color, steer, spin, braking, roll, pitch, shadow)
    elif cat == "bike":
        draw_bike(mi, color, steer, spin, braking, roll, pitch, shadow)
    elif cat == "truck":
        draw_truck(mi, color, steer, spin, braking, roll, pitch, shadow, aux)
    else:
        draw_plane(mi, color, steer, spin, braking, roll, pitch, shadow, prop, burn, gear)


def road_wear(p, kmh, dt, audio=None):
    """Driving fast over broken road or gravel slowly damages the vehicle (nothing below 45 km/h; monster trucks are immune)."""
    if p.surf in ("rough", "dirt") and kmh > 45.0 and p.model.get("kind") != "monster":
        p.damage = min(1.0, p.damage + (kmh - 45.0) * 0.00018 * dt)


def draw_beams(mi, pitch=0.0):
    """Light beams, glowing lamps and red tail glow of a vehicle (drawn at night or when lights are on)."""
    m = VEHICLES[mi]
    cat = m["cat"]
    zf, hw = m["L"] * 0.5, m["W"] * 0.5
    xs = (0.0,) if cat == "bike" else (-hw * 0.6, hw * 0.6)
    ly = clamp(m.get("hn", 0.8) * 0.62, 0.45, 1.5)
    glPushMatrix()
    glRotatef(pitch, 1, 0, 0)
    glDisable(GL_LIGHTING)
    glDisable(GL_TEXTURE_2D)
    glDepthMask(GL_FALSE)
    glEnable(GL_BLEND)
    glBlendFunc(GL_SRC_ALPHA, GL_ONE)
    glBegin(GL_QUADS)
    for sx in xs:                                                # light pool on the road
        glColor4f(1.0, 0.95, 0.75, 0.34); glVertex3f(sx - 0.3, 0.09, zf + 0.2); glVertex3f(sx + 0.3, 0.09, zf + 0.2)
        glColor4f(1.0, 0.95, 0.75, 0.0); glVertex3f(sx + 3.6, 0.09, zf + 28.0); glVertex3f(sx - 3.6, 0.09, zf + 28.0)
    glEnd()
    glBegin(GL_TRIANGLES)
    for sx in xs:                                                # visible cone of light in the air
        glColor4f(1.0, 0.95, 0.8, 0.20); glVertex3f(sx, ly, zf + 0.1)
        glColor4f(1.0, 0.95, 0.8, 0.0); glVertex3f(sx - 1.6, 0.15, zf + 22.0); glVertex3f(sx + 1.6, 0.15, zf + 22.0)
    glEnd()
    glBegin(GL_QUADS)
    for sx in xs:                                                # lamp glow seen from the front
        for r, a in ((0.22, 0.9), (0.55, 0.28)):
            glColor4f(1.0, 0.97, 0.85, a)
            glVertex3f(sx - r, ly - r, zf + 0.05); glVertex3f(sx + r, ly - r, zf + 0.05)
            glVertex3f(sx + r, ly + r, zf + 0.05); glVertex3f(sx - r, ly + r, zf + 0.05)
    for sx in xs:                                                # tail lights seen from behind
        for r, a in ((0.14, 0.8), (0.4, 0.22)):
            glColor4f(1.0, 0.08, 0.05, a)
            glVertex3f(sx - r, ly - r * 0.6, -zf - 0.05); glVertex3f(sx + r, ly - r * 0.6, -zf - 0.05)
            glVertex3f(sx + r, ly + r * 0.6, -zf - 0.05); glVertex3f(sx - r, ly + r * 0.6, -zf - 0.05)
    glEnd()
    glDepthMask(GL_TRUE)
    glDisable(GL_BLEND)
    glEnable(GL_LIGHTING)
    glPopMatrix()


def place_car(x, y, z, heading, mi, color, **kw):
    cat = VEHICLES[mi]["cat"]
    lights = kw.pop("lights", None)
    squash = kw.pop("squash", 0.0)
    if lights is None:
        lights = daylight() < 0.45                                # every vehicle switches its lights on at night
    if squash > 0.0:
        color = shade(color, 1.0 - 0.55 * squash)
    glPushMatrix()
    if cat == "plane" and y > 0.3:                    # shadow stays on the ground
        glTranslatef(x, 0, z)
        glRotatef(math.degrees(heading), 0, 1, 0)
        glCallList(get_shadow_list(mi))
        glTranslatef(0, y, 0)
        kw["shadow"] = False
    else:
        glTranslatef(x, y, z)
        glRotatef(math.degrees(heading), 0, 1, 0)
    if squash > 0.0:                                              # flattened by a monster truck
        glScalef(1.0 + 0.10 * squash, 1.0 - 0.72 * squash, 1.0 + 0.06 * squash)
    draw_vehicle(mi, color, **kw)
    if lights and cat != "plane":
        draw_beams(mi, kw.get("pitch", 0.0))
    glPopMatrix()


def garage_scale(mi):
    """How big a vehicle is shown in the garage (cars = 1, big things shrink, bikes grow)."""
    m = VEHICLES[mi]
    if m["cat"] == "car":
        return 1.0
    size = max(m["L"], m["W"] * 0.9) if m["cat"] == "plane" else m["L"]
    return clamp(7.0 / size, 0.3, 1.9)


# =============================================================================
#  THE CITY
# =============================================================================
AWNING_COLORS = [(0.10, 0.30, 0.75), (0.75, 0.12, 0.10), (0.10, 0.55, 0.25), (0.95, 0.55, 0.10)]
GLASS_TINTS = [(0.55, 0.75, 0.95), (0.65, 0.82, 0.82), (0.72, 0.74, 0.80), (0.45, 0.62, 0.72)]
OFFICE_TINTS = [(1.0, 0.95, 0.85), (0.90, 0.92, 0.96), (0.96, 0.86, 0.72), (0.82, 0.84, 0.88)]
BRICK_TINTS = [(1.0, 1.0, 1.0), (1.0, 0.90, 0.85), (0.92, 0.88, 0.85)]


def circle_vs_aabb(cx, cz, r, x0, z0, x1, z1):
    px = clamp(cx, x0, x1)
    pz = clamp(cz, z0, z1)
    dx, dz = cx - px, cz - pz
    d2 = dx * dx + dz * dz
    if d2 >= r * r:
        return None
    if d2 > 1e-9:
        d = math.sqrt(d2)
        return dx / d, dz / d, r - d
    left, right, top, bottom = cx - x0, x1 - cx, cz - z0, z1 - cz
    mn = min(left, right, top, bottom)
    if mn == left:
        return -1.0, 0.0, left + r
    if mn == right:
        return 1.0, 0.0, right + r
    if mn == top:
        return 0.0, -1.0, top + r
    return 0.0, 1.0, bottom + r




# =============================================================================
#  AUDIO  -  every sound is generated by code (no sound files needed)
# =============================================================================
SR = 22050
ENGINE_LOOP = int(SR * 0.4)          # length of one engine loop (samples)
LOOP_CH = {"horn": 10, "screech": 11, "nitro": 12, "wind": 13, "turbo_lo": 14, "turbo_hi": 15, "rain": 16}


def _noise(n, rnd):
    return [rnd.uniform(-1.0, 1.0) for _ in range(n)]


def _lowpass(sig, a):
    y, out = 0.0, []
    for x in sig:
        y += a * (x - y)
        out.append(y)
    return out


def _highpass(sig, a):
    y, out = 0.0, []
    for x in sig:
        y += a * (x - y)
        out.append(x - y)
    return out


def _loopify(sig, m=400):
    """Crossfade the end into the start so the sound loops without a click."""
    n = len(sig)
    ln = n - m
    out = sig[:ln]
    for i in range(m):
        w = i / float(m)
        out[i] = sig[i] * w + sig[ln + i] * (1.0 - w)
    return out


def _norm(sig, peak=0.9):
    p = max(max(sig), -min(sig)) or 1.0
    k = peak / p
    return [v * k for v in sig]


def fx_beep(freq, dur, vol=0.5, harm=0.0):
    n = int(SR * dur)
    out = []
    for i in range(n):
        t = i / SR
        env = min(1.0, t / 0.01) * min(1.0, (dur - t) / 0.05)
        out.append(vol * env * (math.sin(2 * math.pi * freq * t) + harm * math.sin(4 * math.pi * freq * t)))
    return out


def fx_notes(notes, vol=0.4, decay=5.0):
    """notes = [(start_seconds, frequency, length_seconds), ...]  -> chime / jingle."""
    total = max(s + d for s, f, d in notes)
    n = int(SR * total) + 1
    out = [0.0] * n
    for s, f, d in notes:
        i0 = int(s * SR)
        for k in range(int(d * SR)):
            if i0 + k >= n:
                break
            t = k / SR
            env = min(1.0, t / 0.005) * math.exp(-t * decay)
            out[i0 + k] += vol * env * (math.sin(2 * math.pi * f * t) + 0.35 * math.sin(4 * math.pi * f * t))
    return out


def fx_sweep(f0, f1, dur, vol=0.4, decay=3.0):
    n = int(SR * dur)
    ph, out = 0.0, []
    for i in range(n):
        t = i / SR
        ph += 2 * math.pi * (f0 + (f1 - f0) * t / dur) / SR
        out.append(math.sin(ph) * min(1.0, t / 0.01) * math.exp(-t * decay) * vol)
    return out


def fx_horn(f1, f2):
    n = int(SR * 0.5)
    f1 = max(1, round(f1 * n / SR)) * SR / n          # whole number of cycles -> seamless loop
    f2 = max(1, round(f2 * n / SR)) * SR / n
    out = []
    for i in range(n):
        t = i / SR
        a, b = 2 * math.pi * f1 * t, 2 * math.pi * f2 * t
        out.append(0.17 * (math.sin(a) + 0.6 * math.sin(2 * a) + 0.3 * math.sin(3 * a)
                           + math.sin(b) + 0.5 * math.sin(2 * b) + 0.2 * math.sin(3 * b)))
    return out


def fx_screech():
    rnd = random.Random(11)
    n = int(SR * 0.6) + 400
    nz = _highpass(_lowpass(_noise(n, rnd), 0.55), 0.22)
    out = []
    for i, v in enumerate(nz):
        t = i / SR
        wob = 0.72 + 0.18 * math.sin(2 * math.pi * 6.0 * t) + 0.10 * math.sin(2 * math.pi * 13.0 * t)
        out.append(v * wob * 1.4 + 0.20 * math.sin(2 * math.pi * (1450 + 120 * math.sin(2 * math.pi * 3 * t)) * t))
    return _norm(_loopify(out), 0.8)


def fx_wind():
    rnd = random.Random(12)
    n = int(SR * 1.0) + 400
    nz = _lowpass(_noise(n, rnd), 0.07)
    return _norm(_loopify(nz), 0.8)


def fx_rain():
    rnd = random.Random(21)
    n = int(SR * 1.2) + 400
    nz = _lowpass(_noise(n, rnd), 0.55)
    hi = [a - b for a, b in zip(_noise(n, rnd), _lowpass(_noise(n, rnd), 0.2))]
    out = [0.7 * nz[i] + 0.12 * hi[i] for i in range(n)]
    return _norm(_loopify(out), 0.6)


def fx_nitro_loop():
    rnd = random.Random(13)
    n = int(SR * 0.6) + 400
    nz = _lowpass(_noise(n, rnd), 0.30)
    out = [v * (0.8 + 0.2 * math.sin(2 * math.pi * 30 * i / SR)) for i, v in enumerate(nz)]
    return _norm(_loopify(out), 0.8)


def fx_turbo(freq):
    n = int(SR * 0.4)
    f = max(1, round(freq * n / SR)) * SR / n
    rnd = random.Random(int(freq))
    nz = _lowpass(_noise(n, rnd), 0.5)
    return [0.45 * math.sin(2 * math.pi * f * i / SR) + 0.06 * nz[i] for i in range(n)]


def fx_crash(heavy):
    rnd = random.Random(5 if heavy else 6)
    n = int(SR * (0.75 if heavy else 0.4))
    nz = _lowpass(_noise(n, rnd), 0.35 if heavy else 0.5)
    out = []
    for i in range(n):
        t = i / SR
        thump = math.sin(2 * math.pi * (55 if heavy else 90) * t * (1 - 0.3 * t)) * math.exp(-t * (7 if heavy else 14))
        ring = (math.sin(2 * math.pi * 830 * t) + 0.7 * math.sin(2 * math.pi * 1290 * t)) * math.exp(-t * 18) * 0.12
        out.append(thump * 0.9 + nz[i] * math.exp(-t * (6 if heavy else 12)) * 1.2 + ring)
    return _norm(out, 0.95)


def fx_scrape():
    rnd = random.Random(7)
    n = int(SR * 0.35)
    nz = _highpass(_noise(n, rnd), 0.35)
    return [v * math.exp(-i / SR * 6) * (0.8 + 0.2 * math.sin(i / SR * 220)) * 0.7 for i, v in enumerate(nz)]


def fx_pop():
    rnd = random.Random(8)
    n = int(SR * 0.16)
    nz = _lowpass(_noise(n, rnd), 0.45)
    return _norm([nz[i] * math.exp(-i / SR * 32) * 1.4 + math.sin(2 * math.pi * 120 * i / SR) * math.exp(-i / SR * 40)
                  for i in range(n)], 0.9)


def fx_bov():
    rnd = random.Random(9)
    n = int(SR * 0.55)
    nz = _highpass(_noise(n, rnd), 0.18)
    out = []
    for i in range(n):
        t = i / SR
        out.append(nz[i] * math.exp(-t * 5.5) * 0.7 + 0.25 * math.sin(2 * math.pi * (3400 - 1800 * t) * t) * math.exp(-t * 7))
    return out


def fx_shift():
    rnd = random.Random(10)
    n = int(SR * 0.09)
    nz = _highpass(_noise(n, rnd), 0.4)
    return [nz[i] * math.exp(-i / SR * 70) * 0.6 + math.sin(2 * math.pi * 170 * i / SR) * math.exp(-i / SR * 45) * 0.6
            for i in range(n)]


def fx_whoosh():
    rnd = random.Random(14)
    n = int(SR * 0.6)
    raw = _noise(n, rnd)
    out, y = [], 0.0
    for i in range(n):
        t = i / n
        env = math.sin(math.pi * t) ** 2
        y += (0.05 + 0.40 * math.sin(math.pi * t)) * (raw[i] - y)
        out.append(y * env * 2.2)
    return _norm(out, 0.9)


def build_fx_list():
    """name -> (float samples, gain)"""
    d = {
        "beep": (fx_beep(660, 0.28, 0.6, 0.15), 0.8),
        "go": (fx_beep(1040, 0.65, 0.6, 0.35), 0.9),
        "ui_move": (fx_beep(1250, 0.045, 0.5), 0.5),
        "ui_select": (fx_sweep(700, 1500, 0.14, 0.7, 6.0), 0.8),
        "ui_back": (fx_sweep(900, 500, 0.12, 0.7, 6.0), 0.7),
        "ding": (fx_notes([(0, 880, 0.5), (0.0, 1320, 0.5)], 0.35, 5.0), 0.9),
        "coin": (fx_notes([(0, 988, 0.1), (0.07, 1319, 0.3)], 0.4, 7.0), 0.8),
        "star": (fx_notes([(0, 784, 0.3), (0.0, 1175, 0.3)], 0.35, 6.0), 0.9),
        "perfect": (fx_sweep(800, 2600, 0.28, 0.6, 4.0), 0.8),
        "fanfare": (fx_notes([(0.0, 523, 0.25), (0.16, 659, 0.25), (0.32, 784, 0.25), (0.48, 1047, 0.9),
                              (0.48, 659, 0.9), (0.48, 784, 0.9)], 0.3, 2.6), 0.9),
        "fail": (fx_notes([(0.0, 392, 0.3), (0.28, 349, 0.3), (0.56, 311, 0.3), (0.84, 233, 0.8)], 0.4, 3.0), 0.9),
        "crash_heavy": (fx_crash(True), 1.0),
        "crash_light": (fx_crash(False), 0.9),
        "scrape": (fx_scrape(), 0.7),
        "pop": (fx_pop(), 0.8),
        "bov": (fx_bov(), 0.7),
        "shift": (fx_shift(), 0.7),
        "whoosh": (fx_whoosh(), 0.8),
        "nitro_start": (fx_sweep(200, 1400, 0.45, 0.5, 2.5), 0.6),
        # loops
        "screech": (fx_screech(), 0.8),
        "wind": (fx_wind(), 0.8),
        "nitro": (fx_nitro_loop(), 0.8),
        "turbo_lo": (fx_turbo(2500), 0.5),
        "turbo_hi": (fx_turbo(4000), 0.5),
        "rain": (fx_rain(), 0.6),
    }
    for i, m in enumerate(VEHICLES):
        d["horn%d" % i] = (fx_horn(*m["horn"]), 0.9)
    return d


# ---------------------------------------------------------------- engines
def synth_piston(p, idle, red, seed):
    """Piston engine: one loop per rpm step, built from overlapping exhaust 'pulses'."""
    N = ENGINE_LOOP
    rnd = random.Random(seed)
    kmin = max(2, round(idle / 120.0 * N / SR))
    kmax = max(kmin + 2, round(red / 120.0 * N / SR))
    nl = 10
    ks = sorted(set(int(round(kmin + (kmax - kmin) * i / (nl - 1.0))) for i in range(nl)))
    layers, pos = [], []
    for K in ks:
        rn = (K - kmin) / float(max(1, kmax - kmin))
        cyc = N / float(K)
        gap = cyc / p["cyl"]
        plen = int(min(gap * 2.4 + 48, 0.03 * SR))
        f = p["res"] * (0.75 + 0.7 * rn)
        dec = p["decay"] * (0.7 + 1.3 * rn)
        h2, h3 = p["harm"]
        shape = []
        for n in range(plen):
            t = n / SR
            a = 2 * math.pi * f * t
            shape.append(min(1.0, n / 5.0) * math.exp(-t * dec) *
                         (math.sin(a) + h2 * math.sin(2 * a + 0.7) + h3 * math.sin(3 * a + 1.4)))
        out = [0.0] * N
        for c in range(K):
            for k in range(p["cyl"]):
                jit = (rnd.random() - 0.5) * 2 * p["lope"] * gap * 0.5
                amp = 1.0 + (rnd.random() - 0.5) * 2 * p["lope"] * 1.6
                i0 = int(c * cyc + k * gap + jit) % N
                for j in range(plen):
                    i = i0 + j
                    if i >= N:
                        i -= N
                    out[i] += amp * shape[j]
                if p["tick"]:                                   # diesel clatter
                    for j in range(14):
                        out[(i0 + j) % N] += p["tick"] * rnd.uniform(-1, 1) * (1 - j / 14.0)
        peak = max(max(out), -min(out)) or 1.0
        nz = _loopify(_lowpass(_noise(N + 300, rnd), 0.25), 300)
        nm = p["noise"]
        mix = []
        for i in range(N):
            v = out[i] / peak
            mix.append(math.tanh(p["drive"] * (v + nz[i] * nm * (0.5 + 0.5 * abs(v)))))
        layers.append(_norm(mix, 0.85))
        pos.append(rn)
    return layers, pos


def synth_electric():
    N = ENGINE_LOOP
    rnd = random.Random(3)
    nz = _loopify(_lowpass(_noise(N + 300, rnd), 0.2), 300)
    layers, pos = [], []
    nl = 9
    for i in range(nl):
        x = i / (nl - 1.0)
        f1 = max(1, round((240 + 2700 * x) * N / SR)) * SR / N
        f2 = max(1, round((70 + 520 * x) * N / SR)) * SR / N
        out = []
        for k in range(N):
            t = k / SR
            a = 2 * math.pi * f1 * t
            out.append(0.55 * math.sin(a) + 0.22 * math.sin(2 * a + 0.5) + 0.12 * math.sin(3 * a + 1.0)
                       + 0.35 * math.sin(2 * math.pi * f2 * t) + 0.05 * nz[k])
        layers.append(_norm(out, 0.8))
        pos.append(x)
    return layers, pos


def synth_jet():
    """Turbine: rushing air + a rising whine + a deep rumble."""
    N = ENGINE_LOOP
    rnd = random.Random(7)
    nz = _loopify(_lowpass(_noise(N + 300, rnd), 0.30), 300)
    nz2 = _loopify(_lowpass(_noise(N + 300, rnd), 0.08), 300)
    layers, pos = [], []
    nl = 9
    for i in range(nl):
        x = i / (nl - 1.0)
        f1 = max(1, round((700 + 3400 * x) * N / SR)) * SR / N
        f2 = max(1, round((45 + 70 * x) * N / SR)) * SR / N
        out = []
        for k in range(N):
            t = k / SR
            out.append(0.9 * nz[k] * (0.4 + 0.6 * x) + 1.1 * nz2[k] * (1.0 - 0.3 * x)
                       + 0.14 * math.sin(2 * math.pi * f1 * t) * (0.3 + 0.7 * x) + 0.25 * math.sin(2 * math.pi * f2 * t))
        layers.append(_norm(out, 0.8))
        pos.append(x)
    return layers, pos


def build_engine(mi):
    m = VEHICLES[mi]
    p = m["snd"]
    if p["kind"] == "electric":
        return synth_electric()
    if p["kind"] == "jet":
        return synth_jet()
    return synth_piston(p, m["idle"], m["red"], 100 + mi)


def make_sound(samples, gain=1.0):
    n = len(samples)
    mono = array.array("h", [int(max(-1.0, min(1.0, s * gain)) * 30000) for s in samples])
    st = array.array("h", bytes(4 * n))
    st[0::2] = mono
    st[1::2] = mono
    return pygame.mixer.Sound(buffer=st.tobytes())


class Audio:
    """Plays all the game sounds. If sound can't start, the game just runs silently."""

    def __init__(self):
        self.ok = False
        self.muted = False
        self.master = 0.85
        self.fx = {}
        self.eng = {}
        self.eng_cur = None
        self.eng_kind = "piston"
        self.loop_on = {}
        self.err = ""
        self.progress = None

    def setup(self, progress=None):
        try:
            if not pygame.mixer.get_init():
                pygame.mixer.init(SR, -16, 2, 512)
            freq, fmt, chans = pygame.mixer.get_init()
            if freq != SR or fmt != -16 or chans != 2:
                pygame.mixer.quit()
                pygame.mixer.init(SR, -16, 2, 512)
                freq, fmt, chans = pygame.mixer.get_init()
                if freq != SR or fmt != -16 or chans != 2:
                    raise RuntimeError("mixer format not supported")
            pygame.mixer.set_num_channels(40)
            pygame.mixer.set_reserved(16)
            if progress:
                progress("Recording sound effects ...")
            for name, (samples, gain) in build_fx_list().items():
                self.fx[name] = make_sound(samples, gain)
            for mi in range(len(CAR_MODELS)):
                if progress:
                    progress("Tuning engine %d / %d  (%s) ..." % (mi + 1, len(CAR_MODELS), CAR_MODELS[mi]["name"]))
                layers, pos = build_engine(mi)
                self.eng[mi] = ([make_sound(l, 0.8) for l in layers], pos,
                                CAR_MODELS[mi]["snd"]["kind"])
            self.ok = True
        except Exception as e:                                  # no sound card, old pygame, ...
            self.ok = False
            self.err = str(e)
            print("Audio disabled:", e)

    # ------------------------------------------------------------ one-shots
    def play(self, name, vol=1.0, pan=0.0):
        if not self.ok or self.muted:
            return
        s = self.fx.get(name)
        if s is None:
            return
        ch = s.play()
        if ch:
            v = vol * self.master
            ch.set_volume(v * (1.0 - max(0.0, pan)), v * (1.0 + min(0.0, pan)))

    # ------------------------------------------------------------ looping sounds
    def loop(self, name, vol, snd=None):
        if not self.ok:
            return
        ch = pygame.mixer.Channel(LOOP_CH[name])
        if vol <= 0.01 or self.muted:
            if self.loop_on.get(name):
                ch.stop()
                self.loop_on[name] = False
            return
        if not self.loop_on.get(name):
            ch.play(snd or self.fx[name], loops=-1)
            self.loop_on[name] = True
        v = min(1.0, vol) * self.master
        ch.set_volume(v, v)

    def horn(self, on, mi):
        if on:
            self.loop("horn", 0.8, self.fx.get("horn%d" % mi))
        else:
            self.loop("horn", 0.0)

    # ------------------------------------------------------------ engine
    def ensure_engine(self, mi):
        """Bikes, trucks and planes are tuned the first time you hear them (keeps start-up fast)."""
        if mi in self.eng:
            return
        m = VEHICLES[mi]
        if self.progress:
            self.progress("Tuning engine  (%s) ..." % m["name"])
        layers, pos = build_engine(mi)
        self.eng[mi] = ([make_sound(l, 0.8) for l in layers], pos, m["snd"]["kind"])

    def engine_select(self, mi):
        if not self.ok or self.eng_cur == mi:
            return
        self.ensure_engine(mi)
        self.engine_stop()
        layers, pos, kind = self.eng[mi]
        self.eng_cur, self.eng_kind = mi, kind
        for i, s in enumerate(layers):
            ch = pygame.mixer.Channel(i)
            ch.play(s, loops=-1)
            ch.set_volume(0.0, 0.0)

    def engine_stop(self):
        if not self.ok:
            return
        for i in range(10):
            pygame.mixer.Channel(i).stop()
        self.eng_cur = None

    def engine_update(self, rpm_n, thr, vol=1.0, shifting=False):
        """rpm_n 0..1 = idle..redline, thr 0..1 = throttle. Crossfades between pitch layers."""
        if not self.ok or self.eng_cur is None:
            return
        layers, pos, kind = self.eng[self.eng_cur]
        rn = clamp(rpm_n, pos[0], pos[-1])
        i = 0
        while i < len(pos) - 2 and rn > pos[i + 1]:
            i += 1
        f = clamp((rn - pos[i]) / max(1e-6, pos[i + 1] - pos[i]), 0.0, 1.0)
        wa, wb = math.cos(f * math.pi / 2), math.sin(f * math.pi / 2)
        load = 0.40 + 0.60 * thr
        if shifting:
            load *= 0.45
        if kind == "electric":
            load *= 0.30 + 0.70 * rn
        base = 0.0 if self.muted else vol * load * self.master
        for k in range(len(layers)):
            v = base * (wa if k == i else wb if k == i + 1 else 0.0)
            pygame.mixer.Channel(k).set_volume(v, v)

    def silence(self):
        if not self.ok:
            return
        pygame.mixer.stop()
        self.loop_on = {}
        self.eng_cur = None

    def toggle_mute(self):
        self.muted = not self.muted
        if self.muted:
            self.silence()
        return self.muted


# =============================================================================
#  SHARED SCENERY HELPERS (used by the city, the highway and the drag strip)
# =============================================================================
def draw_tree(x, y0, z, h, r, g):
    glPushMatrix()
    glTranslatef(x, y0, z)
    glColor3f(0.33, 0.22, 0.14)
    glPushMatrix(); glScalef(1.0, h, 1.0); glCallList(LISTS["trunk"]); glPopMatrix()
    glColor3f(0.16 + g, 0.46 + g * 1.2, 0.14 + g * 0.5)
    glPushMatrix(); glTranslatef(0, h + r * 0.55, 0); glScalef(r, r * 0.9, r); glCallList(LISTS["crown"]); glPopMatrix()
    glColor3f(0.20 + g, 0.52 + g, 0.16)
    glPushMatrix(); glTranslatef(r * 0.45, h + r * 0.2, r * 0.2)
    glScalef(r * 0.65, r * 0.6, r * 0.65); glCallList(LISTS["crown"]); glPopMatrix()
    glPopMatrix()


def tbox(x0, z0, x1, z1, ya, yb, style, tint, rnd, antenna=False):
    """Textured building block with roof slab, rooftop units and optional antenna."""
    glEnable(GL_TEXTURE_2D)
    glBindTexture(GL_TEXTURE_2D, TEX[style])
    glColor3f(*tint)
    ux = max(1, round((x1 - x0) / 8.0))
    uz = max(1, round((z1 - z0) / 8.0))
    v = max(1, round((yb - ya) / 7.0))
    draw_textured_walls(x0, z0, x1, z1, ya, yb, ux, uz, v)
    glDisable(GL_TEXTURE_2D)
    glColor3f(0.42, 0.42, 0.45)
    draw_box(x0 - 0.15, yb, z0 - 0.15, x1 + 0.15, yb + 0.6, z1 + 0.15)
    glColor3f(0.60, 0.61, 0.63)
    for _ in range(rnd.randint(1, 3)):
        w = rnd.uniform(2.0, 4.5)
        cx = rnd.uniform(x0 + w, max(x0 + w + 0.01, x1 - w))
        cz = rnd.uniform(z0 + w, max(z0 + w + 0.01, z1 - w))
        draw_box(cx - w / 2, yb + 0.6, cz - w / 2, cx + w / 2, yb + 0.6 + rnd.uniform(1.0, 2.5), cz + w / 2)
    if antenna:
        cx, cz = (x0 + x1) / 2.0, (z0 + z1) / 2.0
        glColor3f(0.75, 0.75, 0.78)
        draw_box(cx - 0.18, yb + 0.6, cz - 0.18, cx + 0.18, yb + 0.6 + rnd.uniform(10, 22), cz + 0.18)


def random_style(rnd, height):
    if height >= 56:
        style = rnd.choice(["glass", "glass", "office"])
    elif height >= 21:
        style = rnd.choice(["office", "brick", "glass", "office"])
    else:
        style = rnd.choice(["brick", "office", "brick"])
    tint = rnd.choice({"glass": GLASS_TINTS, "office": OFFICE_TINTS, "brick": BRICK_TINTS}[style])
    return style, tint


# =============================================================================
#  PARTICLES (smoke, sparks, flames, dust ...) and SKID MARKS
# =============================================================================
CAM = {"right": (1.0, 0.0, 0.0), "up": (0.0, 1.0, 0.0), "eye": (0.0, 0.0, 0.0)}


class Particles:
    MAX = 230

    def __init__(self):
        self.p = []

    def clear(self):
        self.p = []

    def emit(self, x, y, z, vx, vy, vz, life, s0, s1, col, add=False, drag=0.0, grav=0.0, a0=1.0):
        if len(self.p) >= self.MAX:
            return
        self.p.append([x, y, z, vx, vy, vz, 0.0, life, s0, s1, col[0], col[1], col[2], a0,
                       1 if add else 0, drag, grav])

    # ---- ready-made effects ----
    def smoke(self, x, y, z, vx, vz, strong=1.0):
        r = random.random
        g = 0.55 + 0.25 * r()
        self.emit(x + (r() - 0.5) * 0.4, y + 0.15, z + (r() - 0.5) * 0.4,
                  vx * 0.25 + (r() - 0.5) * 1.2, 0.6 + r() * 1.0, vz * 0.25 + (r() - 0.5) * 1.2,
                  0.9 + r() * 0.6, 0.5, 2.6 + strong, (g, g, g), False, 1.2, 0.0, 0.55 * min(1.0, strong))

    def snowpuff(self, x, y, z, vx, vz):
        r = random.random
        self.emit(x, y + 0.1, z, vx * 0.2 + (r() - 0.5), 0.5 + r() * 0.8, vz * 0.2 + (r() - 0.5),
                  0.8, 0.4, 2.0, (0.95, 0.96, 1.0), False, 1.5, 0.0, 0.6)

    def dust(self, x, y, z, vx, vz):
        r = random.random
        self.emit(x, y + 0.1, z, vx * 0.2 + (r() - 0.5), 0.5 + r() * 0.8, vz * 0.2 + (r() - 0.5),
                  0.8, 0.4, 2.0, (0.55, 0.45, 0.30), False, 1.5, 0.0, 0.45)

    def sparks(self, x, y, z, n, speed=7.0):
        for _ in range(n):
            a = random.uniform(0, 2 * math.pi)
            s = random.uniform(0.3, 1.0) * speed
            self.emit(x, y + 0.4, z, math.cos(a) * s, random.uniform(1.0, 5.0), math.sin(a) * s,
                      random.uniform(0.25, 0.6), 0.16, 0.03, (1.0, random.uniform(0.6, 0.9), 0.25),
                      True, 0.5, -14.0, 1.0)

    def flame(self, x, y, z, vx, vy, vz, blue=False, size=0.5):
        col = (0.3, 0.55, 1.0) if blue else (1.0, random.uniform(0.45, 0.75), 0.15)
        self.emit(x, y, z, vx, vy, vz, random.uniform(0.18, 0.32), size, size * 0.2, col, True, 3.0, 0.0, 0.9)

    def burst(self, x, y, z, col, n=22, speed=6.0):
        for _ in range(n):
            a = random.uniform(0, 2 * math.pi)
            b = random.uniform(-0.2, 1.0)
            s = random.uniform(0.4, 1.0) * speed
            self.emit(x, y, z, math.cos(a) * s * (1 - 0.4 * b), b * s, math.sin(a) * s * (1 - 0.4 * b),
                      random.uniform(0.5, 1.0), 0.45, 0.05, col, True, 1.2, -4.0, 1.0)

    def update(self, dt):
        alive = []
        for q in self.p:
            q[6] += dt
            if q[6] >= q[7]:
                continue
            k = max(0.0, 1.0 - q[15] * dt)
            q[3] *= k; q[4] *= k; q[5] *= k
            q[4] += q[16] * dt
            q[0] += q[3] * dt; q[1] += q[4] * dt; q[2] += q[5] * dt
            alive.append(q)
        self.p = alive

    def draw(self):
        if not self.p:
            return
        rx, ry, rz = CAM["right"]
        ux, uy, uz = CAM["up"]
        glDisable(GL_LIGHTING)
        glEnable(GL_BLEND)
        glDepthMask(GL_FALSE)
        glEnable(GL_TEXTURE_2D)
        glBindTexture(GL_TEXTURE_2D, TEX["soft"])
        for add in (0, 1):
            glBlendFunc(GL_SRC_ALPHA, GL_ONE if add else GL_ONE_MINUS_SRC_ALPHA)
            glBegin(GL_QUADS)
            for q in self.p:
                if q[14] != add:
                    continue
                k = q[6] / q[7]
                s = q[8] + (q[9] - q[8]) * k
                glColor4f(q[10], q[11], q[12], q[13] * (1.0 - k) * (1.0 - k * 0.3))
                x, y, z = q[0], q[1], q[2]
                glTexCoord2f(0, 0); glVertex3f(x + (-rx - ux) * s, y + (-ry - uy) * s, z + (-rz - uz) * s)
                glTexCoord2f(1, 0); glVertex3f(x + (rx - ux) * s, y + (ry - uy) * s, z + (rz - uz) * s)
                glTexCoord2f(1, 1); glVertex3f(x + (rx + ux) * s, y + (ry + uy) * s, z + (rz + uz) * s)
                glTexCoord2f(0, 1); glVertex3f(x + (-rx + ux) * s, y + (-ry + uy) * s, z + (-rz + uz) * s)
            glEnd()
        glDisable(GL_TEXTURE_2D)
        glDepthMask(GL_TRUE)
        glDisable(GL_BLEND)
        glEnable(GL_LIGHTING)


class SkidMarks:
    MAX = 170

    def __init__(self):
        self.segs = []
        self.last = {}

    def clear(self):
        self.segs = []
        self.last = {}

    def add(self, wid, x, z, y, inten):
        last = self.last.get(wid)
        if last is None:
            self.last[wid] = (x, z)
            return
        dx, dz = x - last[0], z - last[1]
        if dx * dx + dz * dz < 0.5:
            return
        if dx * dx + dz * dz > 25.0:           # teleport -> start a new line
            self.last[wid] = (x, z)
            return
        self.segs.append([last[0], last[1], x, z, y, inten, 0.0])
        if len(self.segs) > self.MAX:
            self.segs.pop(0)
        self.last[wid] = (x, z)

    def lift(self, wid):
        self.last.pop(wid, None)

    def update(self, dt):
        if self.segs:
            for s in self.segs:
                s[6] += dt
            self.segs = [s for s in self.segs if s[6] < 30.0]

    def draw(self, eye):
        if not self.segs:
            return
        glDisable(GL_LIGHTING)
        glEnable(GL_BLEND)
        glBlendFunc(GL_SRC_ALPHA, GL_ONE_MINUS_SRC_ALPHA)
        glDepthMask(GL_FALSE)
        glEnable(GL_POLYGON_OFFSET_FILL)
        glPolygonOffset(-3.0, -3.0)
        glBegin(GL_QUADS)
        for x0, z0, x1, z1, y, inten, age in self.segs:
            if abs(x0 - eye[0]) > 90 or abs(z0 - eye[2]) > 90:
                continue
            dx, dz = x1 - x0, z1 - z0
            ln = math.hypot(dx, dz) or 1.0
            px, pz = -dz / ln * 0.16, dx / ln * 0.16
            glColor4f(0.02, 0.02, 0.02, 0.55 * inten * (1.0 - age / 30.0))
            glVertex3f(x0 - px, y + 0.02, z0 - pz); glVertex3f(x0 + px, y + 0.02, z0 + pz)
            glVertex3f(x1 + px, y + 0.02, z1 + pz); glVertex3f(x1 - px, y + 0.02, z1 - pz)
        glEnd()
        glDisable(GL_POLYGON_OFFSET_FILL)
        glDepthMask(GL_TRUE)
        glDisable(GL_BLEND)
        glEnable(GL_LIGHTING)
class ChaseCamera:
    MODES = [("Chase", 7.5, 2.8), ("Close", 5.2, 1.9), ("Far", 12.5, 5.5), ("Bumper", 0.0, 0.0)]

    def __init__(self):
        self.mode = 0
        self.h = 0.0
        self.fov = 62.0
        self.shake = 0.0

    @property
    def name(self):
        return self.MODES[self.mode][0]

    @staticmethod
    def rig(m):
        """Camera rules of one vehicle, worked out from its own size and weight:
           (distance scale, height scale, look-at height, look-ahead, weight)."""
        if m["cat"] == "plane":
            k = m.get("camk", 1.0)
            return k, k, k, 5.0, 1.0
        L, W, hr = m["L"], m["W"], m["hr"]
        weight = clamp(L * W / 9.0, 0.6, 3.5)                  # a car = 1.0, a semi truck = 3.5
        dist_k = clamp(0.55 + 0.45 * L / 4.6, 0.75, 2.3)       # longer vehicle -> camera further back
        height_k = clamp(0.45 + 0.55 * hr / 1.4, 0.75, 2.4)    # taller vehicle -> camera higher
        look_h = clamp(hr * 0.55, 0.7, 2.4)                    # aim at the middle of the body
        return dist_k, height_k, look_h, 4.0 + 0.3 * L, weight

    def next_mode(self):
        self.mode = (self.mode + 1) % len(self.MODES)

    def update(self, car, dt):
        speed = math.hypot(car.vx, car.vz)
        target = car.h
        if speed > 4.0 and car.vf > 0:
            vh = math.atan2(car.vx, car.vz)
            target = car.h + wrap_angle(vh - car.h) * clamp(speed / 25.0, 0.0, 1.0) * 0.4
        if self.mode == 3:
            self.h = car.h
        else:
            wt = self.rig(car.model)[4]                    # heavy vehicles swing the camera round more slowly
            self.h += wrap_angle(target - self.h) * (1.0 - math.exp(-5.0 / (0.7 + 0.3 * wt) * dt))
        size = self.rig(car.model)[0]
        fov_t = 62.0 + min(speed * 3.6, 300.0) * 0.06 + (9.0 if car.boosting else 0.0) + clamp((size - 1.0) * 5.0, -3.0, 6.0)
        self.fov += (fov_t - self.fov) * min(1.0, 4.0 * dt)
        if car.impact > 5.0:
            self.shake = max(self.shake, min(1.0, car.impact / 22.0))
        self.shake = max(0.0, self.shake - dt * 2.5)

    def view(self, car):
        speed = math.hypot(car.vx, car.vz)
        if self.mode == 3:
            fx, fz = math.sin(car.h), math.cos(car.h)
            L = car.model["L"]
            ex, ez = car.x + fx * (L / 2 + 0.1), car.z + fz * (L / 2 + 0.1)
            ey = car.y + (car.model["hn"] + car.model["hb"]) * 0.5 + 0.45     # driver's eye height, at the bumper
            eye = (ex, ey, ez)
            slope = math.tan(math.radians(-car.pitch)) * 30.0 if car.model["cat"] == "plane" else 0.0
            look = (ex + fx * 30, ey - 0.6 + slope, ez + fz * 30)
        else:
            _, dist, height = self.MODES[self.mode]
            dk, hk, lh, ahead, _w = self.rig(car.model)
            dist = (dist + speed * 0.035) * dk
            height *= hk
            fx, fz = math.sin(self.h), math.cos(self.h)
            eye = (car.x - fx * dist, max(1.0, car.y + height), car.z - fz * dist)
            look = (car.x + fx * ahead, car.y + lh, car.z + fz * ahead)
        if self.shake > 0:
            s = self.shake * 0.35
            eye = (eye[0] + random.uniform(-s, s), eye[1] + random.uniform(-s, s), eye[2] + random.uniform(-s, s))
        return eye, look


# =============================================================================
#  2D / HUD HELPERS
# =============================================================================
def begin_2d(w, h):
    glMatrixMode(GL_PROJECTION)
    glPushMatrix()
    glLoadIdentity()
    glOrtho(0, w, h, 0, -1, 1)
    glMatrixMode(GL_MODELVIEW)
    glPushMatrix()
    glLoadIdentity()
    glDisable(GL_DEPTH_TEST)
    glDisable(GL_LIGHTING)
    glDisable(GL_FOG)
    glDisable(GL_TEXTURE_2D)
    glEnable(GL_BLEND)
    glBlendFunc(GL_SRC_ALPHA, GL_ONE_MINUS_SRC_ALPHA)


def end_2d():
    glDisable(GL_BLEND)
    glEnable(GL_DEPTH_TEST)
    glMatrixMode(GL_PROJECTION)
    glPopMatrix()
    glMatrixMode(GL_MODELVIEW)
    glPopMatrix()


def rect2d(x, y, w, h, color):
    glColor4f(*color)
    glBegin(GL_QUADS)
    glVertex2f(x, y); glVertex2f(x + w, y); glVertex2f(x + w, y + h); glVertex2f(x, y + h)
    glEnd()


def frame2d(x, y, w, h, color, width=2.0):
    glColor4f(*color)
    glLineWidth(width)
    glBegin(GL_LINE_LOOP)
    glVertex2f(x, y); glVertex2f(x + w, y); glVertex2f(x + w, y + h); glVertex2f(x, y + h)
    glEnd()


def arc2d(cx, cy, r0, r1, a0, a1, color, steps=48):
    glColor4f(*color)
    glBegin(GL_TRIANGLE_STRIP)
    for i in range(steps + 1):
        a = a0 + (a1 - a0) * i / steps
        c, s = math.cos(a), math.sin(a)
        glVertex2f(cx + c * r0, cy - s * r0)
        glVertex2f(cx + c * r1, cy - s * r1)
    glEnd()


class TextRenderer:
    def __init__(self):
        self.fonts = {}
        self.cache = {}

    def _font(self, size):
        if size not in self.fonts:
            self.fonts[size] = pygame.font.Font(None, size)
        return self.fonts[size]

    def _get(self, text, size):
        key = (text, size)
        if key not in self.cache:
            if len(self.cache) > 300:
                glDeleteTextures([v[0] for v in self.cache.values()])
                self.cache.clear()
            surf = self._font(size).render(text, True, (255, 255, 255))
            w, h = surf.get_size()
            data = pygame.image.tostring(surf, "RGBA", True)
            tid = glGenTextures(1)
            glBindTexture(GL_TEXTURE_2D, tid)
            glPixelStorei(GL_UNPACK_ALIGNMENT, 1)
            glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MIN_FILTER, GL_LINEAR)
            glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MAG_FILTER, GL_LINEAR)
            glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_WRAP_S, GL_CLAMP_TO_EDGE)
            glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_WRAP_T, GL_CLAMP_TO_EDGE)
            glTexImage2D(GL_TEXTURE_2D, 0, GL_RGBA, w, h, 0, GL_RGBA, GL_UNSIGNED_BYTE, data)
            self.cache[key] = (tid, w, h)
        return self.cache[key]

    @staticmethod
    def _quad(x, y, w, h):
        glBegin(GL_QUADS)
        glTexCoord2f(0, 1); glVertex2f(x, y)
        glTexCoord2f(1, 1); glVertex2f(x + w, y)
        glTexCoord2f(1, 0); glVertex2f(x + w, y + h)
        glTexCoord2f(0, 0); glVertex2f(x, y + h)
        glEnd()

    def draw(self, text, x, y, size=26, color=(255, 255, 255), align="l", shadow=True, alpha=1.0):
        tid, w, h = self._get(text, size)
        if align == "c":
            x -= w / 2.0
        elif align == "r":
            x -= w
        glEnable(GL_TEXTURE_2D)
        glBindTexture(GL_TEXTURE_2D, tid)
        if shadow:
            glColor4f(0, 0, 0, 0.7 * alpha)
            self._quad(x + 2, y + 2, w, h)
        glColor4f(color[0] / 255.0, color[1] / 255.0, color[2] / 255.0, alpha)
        self._quad(x, y, w, h)
        glDisable(GL_TEXTURE_2D)


# =============================================================================
#  GARAGE SCENE
# =============================================================================
class GarageScene:
    def __init__(self):
        q = gluNewQuadric()
        self.room = glGenLists(1)
        glNewList(self.room, GL_COMPILE)
        S, H = 26.0, 13.0
        # floor
        glEnable(GL_TEXTURE_2D)
        glBindTexture(GL_TEXTURE_2D, TEX["pavement"])
        glColor3f(0.45, 0.47, 0.54)
        uv = S * 2 / 5.0
        glBegin(GL_QUADS)
        glNormal3f(0, 1, 0)
        glTexCoord2f(0, 0); glVertex3f(-S, 0, -S)
        glTexCoord2f(uv, 0); glVertex3f(S, 0, -S)
        glTexCoord2f(uv, uv); glVertex3f(S, 0, S)
        glTexCoord2f(0, uv); glVertex3f(-S, 0, S)
        glEnd()
        glDisable(GL_TEXTURE_2D)
        # walls + ceiling
        glColor3f(0.22, 0.24, 0.31)
        draw_box(-S - 1, 0, -S - 1, S + 1, H, -S)
        draw_box(-S - 1, 0, S, S + 1, H, S + 1)
        draw_box(-S - 1, 0, -S, -S, H, S)
        draw_box(S, 0, -S, S + 1, H, S)
        draw_box(-S - 1, H, -S - 1, S + 1, H + 1, S + 1)
        # pillars
        for px, pz in ((-S + 2, -S + 2), (S - 2, -S + 2), (-S + 2, S - 2), (S - 2, S - 2),
                       (-S + 2, 0), (S - 2, 0)):
            glColor3f(0.32, 0.34, 0.38)
            draw_box(px - 0.9, 0, pz - 0.9, px + 0.9, H, pz + 0.9)
            glColor3f(0.95, 0.80, 0.10)
            draw_box(px - 0.95, 0, pz - 0.95, px + 0.95, 1.2, pz + 0.95)
        # tool chests and tyre stacks
        for tx, tz, w in ((-14, -S + 1.4, 3.0), (-9.5, -S + 1.4, 3.0), (18, -S + 1.4, 3.4)):
            glColor3f(0.75, 0.10, 0.08)
            draw_box(tx - w / 2, 0, tz - 0.9, tx + w / 2, 2.4, tz + 0.9)
            glColor3f(0.12, 0.12, 0.13)
            for k in range(4):
                draw_box(tx - w / 2 + 0.1, 0.3 + k * 0.55, tz + 0.88, tx + w / 2 - 0.1, 0.6 + k * 0.55, tz + 0.93)
        glColor3f(0.08, 0.08, 0.09)
        for sx, sz in ((-S + 5, 9), (-S + 5, 11.2), (S - 5, -10), (S - 5, -12.2)):
            for k in range(4):
                glPushMatrix()
                glTranslatef(sx, 0.18 + k * 0.36, sz)
                glRotatef(-90, 1, 0, 0)
                gluCylinder(q, 0.55, 0.55, 0.3, 14, 1)
                gluDisk(q, 0.2, 0.55, 14, 1)
                glPopMatrix()
        # turntable
        glPushMatrix()
        glRotatef(-90, 1, 0, 0)
        glColor3f(0.12, 0.12, 0.14)
        gluCylinder(q, 4.4, 4.4, 0.3, 48, 1)
        glTranslatef(0, 0, 0.3)
        glColor3f(0.20, 0.20, 0.23)
        gluDisk(q, 0.0, 4.4, 48, 1)
        glPopMatrix()
        # glowing details (no lighting)
        glDisable(GL_LIGHTING)
        glPushMatrix()
        glTranslatef(0, 0.32, 0)
        glRotatef(-90, 1, 0, 0)
        glColor3f(0.10, 0.80, 1.0)
        gluDisk(q, 4.0, 4.25, 48, 1)
        glPopMatrix()
        for (c, y) in (((0.10, 0.80, 1.0), 3.2), ((1.0, 0.55, 0.10), 3.7)):
            glColor3f(*c)
            draw_box(-S, y, -S + 0.02, S, y + 0.25, -S + 0.12)
            draw_box(-S + 0.02, y, -S, -S + 0.12, y + 0.25, S)
            draw_box(S - 0.12, y, -S, S - 0.02, y + 0.25, S)
        glColor3f(1.0, 1.0, 0.95)
        for lx in (-16, 0, 16):
            for lz in (-16, 0, 16):
                draw_box(lx - 3, H - 0.25, lz - 1.2, lx + 3, H, lz + 1.2)
        glEnable(GL_LIGHTING)
        glEndList()

    def draw(self, sel_mi, color, yaw, pop, w, h, spin=0.0, prop=0.0, burn=0.0, aux=0.0):
        m = VEHICLES[sel_mi]
        sc = garage_scale(sel_mi)
        dist = 9.5 + (m["L"] - 4.6) * 0.8 if m["cat"] == "car" else 9.5
        ly = 0.85 if m["cat"] == "car" else clamp(m["hr"] * sc * 0.45, 0.6, 1.7)
        eye = (math.sin(yaw) * dist, 2.1, math.cos(yaw) * dist)
        set_camera(w, h, eye, (0, ly, 0), 50.0, ambient=(0.42, 0.44, 0.50, 1.0))
        glDisable(GL_FOG)
        glCallList(self.room)
        others = [i for i in CAT_INDEX[m["cat"]] if i != sel_mi]
        n = len(others)
        for k, mi in enumerate(others):
            a = math.radians(-70 + 140 * k / max(1, n - 1))
            x, z = math.sin(a) * 17.0, -math.cos(a) * 17.0
            s2 = garage_scale(mi)
            glPushMatrix()
            glTranslatef(x, 0, z)
            glScalef(s2, s2, s2)
            glRotatef(math.degrees(math.atan2(-x, -z)), 0, 1, 0)
            draw_vehicle(mi, COLORS[VEHICLES[mi]["color"]][1], prop=prop * 0.3)
            glPopMatrix()
        glPushMatrix()
        glTranslatef(0, 0.3, 0)
        s = (1.0 - 0.18 * pop * pop) * sc
        glScalef(s, s, s)
        draw_vehicle(sel_mi, color, shadow=False, spin=spin, prop=prop, burn=burn, aux=aux)
        glPopMatrix()


# =============================================================================
#  CAMERA / SCENE SETUP
# =============================================================================
def set_camera(w, h, eye, look, fov, ambient=None):
    if ambient is None:
        ambient = env_ambient()
    glEnable(GL_DEPTH_TEST)
    glEnable(GL_LIGHTING)
    glMatrixMode(GL_PROJECTION)
    glLoadIdentity()
    gluPerspective(fov, w / float(max(h, 1)), 0.4, 1100.0)
    glMatrixMode(GL_MODELVIEW)
    glLoadIdentity()
    gluLookAt(eye[0], eye[1], eye[2], look[0], look[1], look[2], 0, 1, 0)
    fx, fy, fz = look[0] - eye[0], look[1] - eye[1], look[2] - eye[2]
    fl = math.sqrt(fx * fx + fy * fy + fz * fz) or 1.0
    fx, fy, fz = fx / fl, fy / fl, fz / fl
    rx, rz = -fz, fx                                   # right = forward x up
    rl = math.hypot(rx, rz) or 1.0
    rx, rz = rx / rl, rz / rl
    CAM["right"] = (rx, 0.0, rz)
    CAM["up"] = (-rz * fy, rz * fx - rx * fz, rx * fy)   # right x forward
    CAM["eye"] = eye
    glLightModelfv(GL_LIGHT_MODEL_AMBIENT, ambient)
    glLightfv(GL_LIGHT0, GL_POSITION, (0.45, 0.85, 0.30, 0.0))
    glLightfv(GL_LIGHT1, GL_POSITION, (-0.50, 0.30, -0.60, 0.0))
    hl = HEADLIGHT                                               # the player's headlights really light the road ahead
    if hl["on"]:
        glEnable(GL_LIGHT2)
        glLightfv(GL_LIGHT2, GL_POSITION, (hl["pos"][0], hl["pos"][1], hl["pos"][2], 1.0))
        glLightfv(GL_LIGHT2, GL_SPOT_DIRECTION, hl["dir"])
        glLightf(GL_LIGHT2, GL_SPOT_CUTOFF, 42.0)
        glLightf(GL_LIGHT2, GL_SPOT_EXPONENT, 8.0)
        glLightf(GL_LIGHT2, GL_CONSTANT_ATTENUATION, 1.0)
        glLightf(GL_LIGHT2, GL_LINEAR_ATTENUATION, 0.018)
        glLightf(GL_LIGHT2, GL_QUADRATIC_ATTENUATION, 0.0012)
        glLightfv(GL_LIGHT2, GL_AMBIENT, (0.0, 0.0, 0.0, 1.0))
        glLightfv(GL_LIGHT2, GL_DIFFUSE, (1.0, 0.94, 0.75, 1.0))
        glLightfv(GL_LIGHT2, GL_SPECULAR, (0.0, 0.0, 0.0, 1.0))
    else:
        glDisable(GL_LIGHT2)


def init_gl():
    global ANISO
    glClearColor(SKY_HORIZON[0], SKY_HORIZON[1], SKY_HORIZON[2], 1.0)
    glEnable(GL_DEPTH_TEST)
    glDepthFunc(GL_LEQUAL)
    glShadeModel(GL_SMOOTH)
    glEnable(GL_NORMALIZE)
    glEnable(GL_COLOR_MATERIAL)
    glColorMaterial(GL_FRONT_AND_BACK, GL_AMBIENT_AND_DIFFUSE)
    glLightModeli(GL_LIGHT_MODEL_TWO_SIDE, GL_TRUE)
    glLightModeli(GL_LIGHT_MODEL_COLOR_CONTROL, GL_SEPARATE_SPECULAR_COLOR)
    glEnable(GL_LIGHT0)
    glLightfv(GL_LIGHT0, GL_AMBIENT, (0.15, 0.15, 0.17, 1.0))
    glLightfv(GL_LIGHT0, GL_DIFFUSE, (0.95, 0.92, 0.82, 1.0))
    glLightfv(GL_LIGHT0, GL_SPECULAR, (1.0, 0.97, 0.90, 1.0))
    glEnable(GL_LIGHT1)
    glLightfv(GL_LIGHT1, GL_AMBIENT, (0.0, 0.0, 0.0, 1.0))
    glLightfv(GL_LIGHT1, GL_DIFFUSE, (0.28, 0.32, 0.42, 1.0))
    glLightfv(GL_LIGHT1, GL_SPECULAR, (0.0, 0.0, 0.0, 1.0))
    glMaterialfv(GL_FRONT_AND_BACK, GL_SPECULAR, (0.0, 0.0, 0.0, 1.0))
    glFogi(GL_FOG_MODE, GL_LINEAR)
    glFogfv(GL_FOG_COLOR, (SKY_HORIZON[0], SKY_HORIZON[1], SKY_HORIZON[2], 1.0))
    glFogf(GL_FOG_START, 150.0)
    glFogf(GL_FOG_END, 560.0)
    glHint(GL_PERSPECTIVE_CORRECTION_HINT, GL_NICEST)
    try:
        glEnable(GL_MULTISAMPLE)
    except Exception:
        pass
    try:
        ANISO = min(8.0, float(glGetFloatv(0x84FF)))        # GL_MAX_TEXTURE_MAX_ANISOTROPY_EXT
    except Exception:
        ANISO = 0.0


def draw_sky(w, h, live=False):
    if live:
        top, hor = env_sky()
    else:
        top, hor = SKY_TOP, SKY_HORIZON
    begin_2d(w, h)
    glBegin(GL_QUADS)
    glColor3f(*top); glVertex2f(0, 0); glVertex2f(w, 0)
    glColor3f(*hor); glVertex2f(w, h * 0.55); glVertex2f(0, h * 0.55)
    glEnd()
    if live:
        night = 1.0 - daylight()
        clear = 1.0 - ENV["rain"]
        if night > 0.25 and clear > 0.05:
            glPointSize(2.0)
            glBegin(GL_POINTS)
            for sx, sy, br in get_stars():
                glColor4f(1, 1, 1, clamp((night - 0.25) * 1.4, 0, 1) * clear * (0.4 + 0.6 * br))
                glVertex2f(sx * w, sy * h)
            glEnd()
        t = ENV["tod"] % 1.0
        for ph, col, rad in ((((t - 0.25) * 2.0), (1.0, 0.93, 0.62), 30), ((((t - 0.75) % 1.0) * 2.0), (0.85, 0.9, 1.0), 22)):
            if 0.0 <= ph <= 1.0 and clear > 0.05:
                cx, cy = w * (0.1 + 0.8 * ph), h * (0.50 - 0.42 * math.sin(math.pi * ph))
                glColor4f(col[0], col[1], col[2], 0.95 * clear)
                glBegin(GL_TRIANGLE_FAN)
                glVertex2f(cx, cy)
                for i in range(25):
                    a = i * math.pi * 2 / 24
                    glVertex2f(cx + math.cos(a) * rad, cy + math.sin(a) * rad)
                glEnd()
    end_2d()




# =============================================================================
#  CITY WORLD  (built block-by-block, so it can be huge)
# =============================================================================
class CityWorld:
    kind = "city"

    def __init__(self, grid, seed):
        self.grid, self.seed = grid, seed
        self.origin = -grid * PITCH / 2.0
        self.min = self.origin - HALF_ROAD - SIDEWALK
        self.max = self.origin + grid * PITCH + HALF_ROAD + SIDEWALK
        self.bounds = (self.min, self.max)
        self.cells = {}
        self.block_lists = {}
        self.block_info = {}
        self.parks = set()
        self.q = gluNewQuadric()
        self._pending = []
        self._last_blk = None
        cen = (grid - 1) / 2.0
        for bi in range(grid):
            for bj in range(grid):
                x0, x1 = self.node(bi) + HALF_ROAD, self.node(bi + 1) - HALF_ROAD
                z0, z1 = self.node(bj) + HALF_ROAD, self.node(bj + 1) - HALF_ROAD
                dist = math.hypot(bi - cen, bj - cen) / (grid / 2.0)
                park = random.Random(seed * 7919 + bi * 131 + bj).random() < 0.13 and dist > 0.15
                self.block_info[(bi, bj)] = (bi, bj, x0, z0, x1, z1, park, max(0.0, 1.0 - dist))
                if park:
                    self.parks.add((bi, bj))
        self.static = glGenLists(1)
        glNewList(self.static, GL_COMPILE)
        self._ground()
        self._boundary()
        glEndList()
        self.mini = glGenLists(1)
        glNewList(self.mini, GL_COMPILE)
        self._minimap()
        glEndList()

    # ---------------------------------------------------------------- basics
    def node(self, i):
        return self.origin + i * PITCH

    def block_of(self, x, z):
        bi = int(clamp((x - self.origin) // PITCH, 0, self.grid - 1))
        bj = int(clamp((z - self.origin) // PITCH, 0, self.grid - 1))
        return bi, bj

    def surface(self, x, z):
        if x < self.min or x > self.max or z < self.min or z > self.max:
            return "grass"
        ax = (x - self.origin + PITCH / 2.0) % PITCH - PITCH / 2.0
        az = (z - self.origin + PITCH / 2.0) % PITCH - PITCH / 2.0
        lo, hi = self.origin - HALF_ROAD, self.origin + self.grid * PITCH + HALF_ROAD
        if lo <= x <= hi and lo <= z <= hi and (abs(ax) < HALF_ROAD or abs(az) < HALF_ROAD):
            return "road"
        bi, bj = int((x - self.origin) // PITCH), int((z - self.origin) // PITCH)
        if (bi, bj) in self.parks:
            return "grass"
        return "sidewalk"

    def spawn_pose(self, mode=None):
        i = j = self.grid // 2
        return self.node(i) - LANE_OFFSETS[1] * TRAFFIC_SIDE, self.node(j) + 16.0, 0.0

    def respawn_pose(self, x, z, h):
        g = self.grid
        ix = int(clamp(round((x - self.origin) / PITCH), 0, g))
        iz = int(clamp(round((z - self.origin) / PITCH), 0, g))
        rx, rz = self.node(ix), self.node(iz)
        off = LANE_OFFSETS[1] * TRAFFIC_SIDE
        if abs(x - rx) <= abs(z - rz):
            sign = 1.0 if math.cos(h) >= 0 else -1.0
            return rx - sign * off, clamp(z, self.min + 20, self.max - 20), (0.0 if sign > 0 else math.pi)
        sign = 1.0 if math.sin(h) >= 0 else -1.0
        return clamp(x, self.min + 20, self.max - 20), rz + sign * off, (math.pi / 2 if sign > 0 else -math.pi / 2)

    # ---------------------------------------------------------------- collisions
    def add_aabb(self, x0, z0, x1, z1, top=200.0):
        col = ("b", x0, z0, x1, z1, top)
        for cx in range(int(x0 // CELL), int(x1 // CELL) + 1):
            for cz in range(int(z0 // CELL), int(z1 // CELL) + 1):
                self.cells.setdefault((cx, cz), []).append(col)

    def add_circle(self, x, z, r):
        col = ("c", x, z, r)
        for cx in range(int((x - r) // CELL), int((x + r) // CELL) + 1):
            for cz in range(int((z - r) // CELL), int((z + r) // CELL) + 1):
                self.cells.setdefault((cx, cz), []).append(col)

    def query(self, x, z, r):
        out = []
        for cx in range(int((x - r) // CELL), int((x + r) // CELL) + 1):
            for cz in range(int((z - r) // CELL), int((z + r) // CELL) + 1):
                lst = self.cells.get((cx, cz))
                if lst:
                    out.extend(lst)
        return out

    # ---------------------------------------------------------------- streaming
    def ensure_all(self):
        for (bi, bj) in self.block_info:
            self.gen_block(bi, bj)

    def ensure(self, x, z, radius):
        bi, bj = self.block_of(x, z)
        for i in range(max(0, bi - radius), min(self.grid, bi + radius + 1)):
            for j in range(max(0, bj - radius), min(self.grid, bj + radius + 1)):
                self.gen_block(i, j)

    def stream(self, x, z, budget=1):
        """Generate a few missing blocks around (x, z) every frame."""
        blk = self.block_of(x, z)
        if blk != self._last_blk:
            self._last_blk = blk
            R = DRAW_BLOCKS + 1
            pend = []
            for i in range(max(0, blk[0] - R), min(self.grid, blk[0] + R + 1)):
                for j in range(max(0, blk[1] - R), min(self.grid, blk[1] + R + 1)):
                    if (i, j) not in self.block_lists:
                        pend.append(((i - blk[0]) ** 2 + (j - blk[1]) ** 2, i, j))
            pend.sort(reverse=True)
            self._pending = pend
        for _ in range(budget):
            if not self._pending:
                break
            _, i, j = self._pending.pop()
            self.gen_block(i, j)

    def draw(self, eye, look):
        glCallList(self.static)
        fx, fz = look[0] - eye[0], look[2] - eye[2]
        fl = math.hypot(fx, fz) or 1.0
        fx, fz = fx / fl, fz / fl
        bi, bj = self.block_of(eye[0], eye[2])
        R = DRAW_BLOCKS
        for i in range(max(0, bi - R), min(self.grid, bi + R + 1)):
            for j in range(max(0, bj - R), min(self.grid, bj + R + 1)):
                lst = self.block_lists.get((i, j))
                if lst is None:
                    continue
                dx = self.node(i) + PITCH / 2.0 - eye[0]
                dz = self.node(j) + PITCH / 2.0 - eye[2]
                if dx * fx + dz * fz < -75.0:
                    continue
                glCallList(lst)

    # ---------------------------------------------------------------- static geometry
    def _ground(self):
        big = 3000.0
        glEnable(GL_TEXTURE_2D)
        glBindTexture(GL_TEXTURE_2D, TEX["grass"])
        glColor3f(0.85, 0.95, 0.8)
        u = big * 2 / 8.0
        glBegin(GL_QUADS)
        glNormal3f(0, 1, 0)
        glTexCoord2f(0, 0); glVertex3f(-big, -0.4, -big)
        glTexCoord2f(u, 0); glVertex3f(big, -0.4, -big)
        glTexCoord2f(u, u); glVertex3f(big, -0.4, big)
        glTexCoord2f(0, u); glVertex3f(-big, -0.4, big)
        glEnd()
        a0 = self.origin - HALF_ROAD
        a1 = self.origin + self.grid * PITCH + HALF_ROAD
        u = (a1 - a0) / 6.0
        glBindTexture(GL_TEXTURE_2D, TEX["asphalt"])
        glColor3f(1, 1, 1)
        glBegin(GL_QUADS)
        glNormal3f(0, 1, 0)
        glTexCoord2f(0, 0); glVertex3f(a0, 0, a0)
        glTexCoord2f(u, 0); glVertex3f(a1, 0, a0)
        glTexCoord2f(u, u); glVertex3f(a1, 0, a1)
        glTexCoord2f(0, u); glVertex3f(a0, 0, a1)
        glEnd()
        glDisable(GL_TEXTURE_2D)

    def _boundary(self):
        sw, mn, mx = SIDEWALK, self.min, self.max
        self._slab(mn, mn, mn + sw, mx, CURB)
        self._slab(mx - sw, mn, mx, mx, CURB)
        self._slab(mn + sw, mn, mx - sw, mn + sw, CURB)
        self._slab(mn + sw, mx - sw, mx - sw, mx, CURB)
        glColor3f(0.62, 0.62, 0.60)
        t = 0.6
        draw_box(mn, CURB, mn, mn + t, CURB + 1.1, mx)
        draw_box(mx - t, CURB, mn, mx, CURB + 1.1, mx)
        draw_box(mn, CURB, mn, mx, CURB + 1.1, mn + t)
        draw_box(mn, CURB, mx - t, mx, CURB + 1.1, mx)

    def _minimap(self):
        a0 = self.origin - HALF_ROAD
        a1 = self.origin + self.grid * PITCH + HALF_ROAD
        glColor3f(0.46, 0.47, 0.52)
        glBegin(GL_QUADS)
        glVertex2f(a0, a0); glVertex2f(a1, a0); glVertex2f(a1, a1); glVertex2f(a0, a1)
        glEnd()
        for (_, _, x0, z0, x1, z1, park, _c) in self.block_info.values():
            glColor3f(*((0.25, 0.52, 0.28) if park else (0.19, 0.21, 0.26)))
            glBegin(GL_QUADS)
            glVertex2f(x0, z0); glVertex2f(x1, z0); glVertex2f(x1, z1); glVertex2f(x0, z1)
            glEnd()

    # ---------------------------------------------------------------- one city block
    def gen_block(self, bi, bj):
        if (bi, bj) in self.block_lists:
            return
        rnd = random.Random(self.seed * 1000003 + bi * 4099 + bj * 17 + 5)
        _, _, x0, z0, x1, z1, park, centrality = self.block_info[(bi, bj)]
        lst = glGenLists(1)
        glNewList(lst, GL_COMPILE)
        self._slab(x0, z0, x1, z1, CURB)
        lot = (x0 + SIDEWALK, z0 + SIDEWALK, x1 - SIDEWALK, z1 - SIDEWALK)
        self._street_trees(x0, z0, x1, z1, rnd)
        for (lx, lz, dx) in ((x0 + 1.0, z0 + 1.0, -1), (x1 - 1.0, z0 + 1.0, 1),
                             (x0 + 1.0, z1 - 1.0, -1), (x1 - 1.0, z1 - 1.0, 1)):
            self._lamp(lx, lz, dx)
        if park:
            self._park(lot, rnd)
        else:
            for sub in self._split_lot(lot, rnd):
                touch = (sub[0] == lot[0], sub[2] == lot[2], sub[1] == lot[1], sub[3] == lot[3])
                floors = 1 + rnd.randint(0, 1 + int(centrality * 14))
                height = 7.0 * floors
                if centrality > 0.5 and rnd.random() < 0.25:
                    height += 7.0 * rnd.randint(2, 6)
                self._building(sub, touch, min(height, 140.0), rnd)
        self._markings_block(bi, bj)
        glEndList()
        self.block_lists[(bi, bj)] = lst

    def _slab(self, x0, z0, x1, z1, h):
        glEnable(GL_TEXTURE_2D)
        glBindTexture(GL_TEXTURE_2D, TEX["pavement"])
        glColor3f(1, 1, 1)
        k = 0.25
        glBegin(GL_QUADS)
        glNormal3f(0, 1, 0)
        glTexCoord2f(x0 * k, z0 * k); glVertex3f(x0, h, z0)
        glTexCoord2f(x1 * k, z0 * k); glVertex3f(x1, h, z0)
        glTexCoord2f(x1 * k, z1 * k); glVertex3f(x1, h, z1)
        glTexCoord2f(x0 * k, z1 * k); glVertex3f(x0, h, z1)
        glEnd()
        glDisable(GL_TEXTURE_2D)
        glColor3f(0.66, 0.66, 0.63)
        glBegin(GL_QUADS)
        glNormal3f(0, 0, 1)
        glVertex3f(x0, 0, z1); glVertex3f(x1, 0, z1); glVertex3f(x1, h, z1); glVertex3f(x0, h, z1)
        glNormal3f(0, 0, -1)
        glVertex3f(x1, 0, z0); glVertex3f(x0, 0, z0); glVertex3f(x0, h, z0); glVertex3f(x1, h, z0)
        glNormal3f(1, 0, 0)
        glVertex3f(x1, 0, z1); glVertex3f(x1, 0, z0); glVertex3f(x1, h, z0); glVertex3f(x1, h, z1)
        glNormal3f(-1, 0, 0)
        glVertex3f(x0, 0, z0); glVertex3f(x0, 0, z1); glVertex3f(x0, h, z1); glVertex3f(x0, h, z0)
        glEnd()

    def _tree(self, x, z, y0, rnd):
        draw_tree(x, y0, z, rnd.uniform(2.6, 3.8), rnd.uniform(1.9, 2.7), rnd.uniform(0.0, 0.12))
        self.add_circle(x, z, 0.5)

    def _lamp(self, x, z, dirx):
        glColor3f(0.30, 0.32, 0.35)
        draw_box(x - 0.12, CURB, z - 0.12, x + 0.12, CURB + 7.5, z + 0.12)
        ax = x + dirx * 2.4
        draw_box(min(x, ax), CURB + 7.3, z - 0.07, max(x, ax), CURB + 7.5, z + 0.07)
        glDisable(GL_LIGHTING)
        glColor3f(1.0, 0.97, 0.80)
        draw_box(ax - 0.45, CURB + 7.15, z - 0.22, ax + 0.45, CURB + 7.30, z + 0.22)
        glEnable(GL_LIGHTING)
        self.add_circle(x, z, 0.3)

    def _street_trees(self, x0, z0, x1, z1, rnd):
        inset, step = 1.5, 12.0
        for zz in (z0 + inset, z1 - inset):
            x = x0 + 9 + rnd.uniform(0, 3)
            while x < x1 - 8:
                if rnd.random() < 0.85:
                    self._tree(x + rnd.uniform(-1, 1), zz, CURB, rnd)
                x += step
        for xx in (x0 + inset, x1 - inset):
            z = z0 + 9 + rnd.uniform(0, 3)
            while z < z1 - 8:
                if rnd.random() < 0.85:
                    self._tree(xx, z + rnd.uniform(-1, 1), CURB, rnd)
                z += step

    def _awnings(self, fp, touch, rnd):
        x0, z0, x1, z1 = fp
        glColor3f(*rnd.choice(AWNING_COLORS))
        y = CURB + 3.4
        zc, hz = (z0 + z1) / 2.0, (z1 - z0) * 0.35
        xc, hx = (x0 + x1) / 2.0, (x1 - x0) * 0.35
        if touch[0] and rnd.random() < 0.6:
            draw_box(x0 - 1.8, y, zc - hz, x0, y + 0.18, zc + hz)
        if touch[1] and rnd.random() < 0.6:
            draw_box(x1, y, zc - hz, x1 + 1.8, y + 0.18, zc + hz)
        if touch[2] and rnd.random() < 0.6:
            draw_box(xc - hx, y, z0 - 1.8, xc + hx, y + 0.18, z0)
        if touch[3] and rnd.random() < 0.6:
            draw_box(xc - hx, y, z1, xc + hx, y + 0.18, z1 + 1.8)

    def _building(self, lot, touch, height, rnd):
        lx0, lz0, lx1, lz1 = lot
        x0, z0, x1, z1 = lx0 + 1.0, lz0 + 1.0, lx1 - 1.0, lz1 - 1.0
        if x1 - x0 < 6 or z1 - z0 < 6:
            return
        y0 = CURB
        style, tint = random_style(rnd, height)
        podium = height >= 49 and min(x1 - x0, z1 - z0) > 26 and rnd.random() < 0.7
        if podium:
            fp = (lx0 + 0.3, lz0 + 0.3, lx1 - 0.3, lz1 - 0.3)
            tbox(fp[0], fp[1], fp[2], fp[3], y0, y0 + 7, "office", (0.95, 0.92, 0.86), rnd)
            ins = rnd.uniform(4.0, 7.0)
            tbox(x0 + ins, z0 + ins, x1 - ins, z1 - ins, y0 + 7.6, y0 + height, style, tint, rnd, height > 70)
        else:
            fp = (x0, z0, x1, z1)
            tbox(x0, z0, x1, z1, y0, y0 + height, style, tint, rnd, height > 70)
        self.add_aabb(*fp, top=y0 + height + (24.0 if height > 70 else 0.0))
        if height <= 21 or podium:
            self._awnings(fp, touch, rnd)

    def _park(self, lot, rnd):
        x0, z0, x1, z1 = lot
        cx, cz = (x0 + x1) / 2.0, (z0 + z1) / 2.0
        glEnable(GL_TEXTURE_2D)
        glBindTexture(GL_TEXTURE_2D, TEX["grass"])
        glColor3f(1, 1, 1)
        k = 1 / 8.0
        glBegin(GL_QUADS)
        glNormal3f(0, 1, 0)
        glTexCoord2f(x0 * k, z0 * k); glVertex3f(x0, CURB + 0.03, z0)
        glTexCoord2f(x1 * k, z0 * k); glVertex3f(x1, CURB + 0.03, z0)
        glTexCoord2f(x1 * k, z1 * k); glVertex3f(x1, CURB + 0.03, z1)
        glTexCoord2f(x0 * k, z1 * k); glVertex3f(x0, CURB + 0.03, z1)
        glEnd()
        glDisable(GL_TEXTURE_2D)
        glColor3f(0.78, 0.74, 0.64)
        draw_box(x0, CURB + 0.03, cz - 1.2, x1, CURB + 0.06, cz + 1.2)
        draw_box(cx - 1.2, CURB + 0.03, z0, cx + 1.2, CURB + 0.06, z1)
        q = self.q
        glPushMatrix()
        glTranslatef(cx, CURB, cz)
        glRotatef(-90, 1, 0, 0)
        glColor3f(0.62, 0.62, 0.64)
        gluCylinder(q, 3.4, 3.4, 0.5, 20, 1)
        gluDisk(q, 0.0, 3.4, 20, 1)
        glColor3f(0.25, 0.55, 0.85)
        glTranslatef(0, 0, 0.45)
        gluDisk(q, 0.0, 3.0, 20, 1)
        glColor3f(0.8, 0.85, 0.9)
        gluCylinder(q, 0.25, 0.15, 1.8, 8, 1)
        glPopMatrix()
        self.add_circle(cx, cz, 3.5)
        for _ in range(16):
            for _try in range(6):
                tx = rnd.uniform(x0 + 2.5, x1 - 2.5)
                tz = rnd.uniform(z0 + 2.5, z1 - 2.5)
                if abs(tx - cx) > 3.2 and abs(tz - cz) > 3.2 and math.hypot(tx - cx, tz - cz) > 6:
                    self._tree(tx, tz, CURB + 0.03, rnd)
                    break
        glColor3f(0.45, 0.30, 0.18)
        for bx, bz, along_x in ((cx - 7, cz + 2.2, True), (cx + 7, cz - 2.2, True),
                                (cx + 2.2, cz + 7, False), (cx - 2.2, cz - 7, False)):
            if along_x:
                draw_box(bx - 1.0, CURB + 0.5, bz - 0.35, bx + 1.0, CURB + 0.65, bz + 0.35)
            else:
                draw_box(bx - 0.35, CURB + 0.5, bz - 1.0, bx + 0.35, CURB + 0.65, bz + 1.0)
            self.add_circle(bx, bz, 0.9)

    def _split_lot(self, lot, rnd):
        x0, z0, x1, z1 = lot
        mode = rnd.choice([1, 2, 2, 3, 4, 4])
        s = rnd.uniform(0.4, 0.6)
        xm, zm = x0 + (x1 - x0) * s, z0 + (z1 - z0) * s
        if mode == 1:
            return [lot]
        if mode == 2:
            return [(x0, z0, xm, z1), (xm, z0, x1, z1)]
        if mode == 3:
            return [(x0, z0, x1, zm), (x0, zm, x1, z1)]
        return [(x0, z0, xm, zm), (xm, z0, x1, zm), (x0, zm, xm, z1), (xm, zm, x1, z1)]

    # ---------------------------------------------------------------- road markings of one block
    def _seg(self, road, seg, along_z, white, yellow):
        c = self.node(road)
        a0 = self.node(seg) + HALF_ROAD
        a1 = self.node(seg + 1) - HALF_ROAD

        def add(lst, lat0, lat1, p0, p1):
            lst.append((lat0, p0, lat1, p1) if along_z else (p0, lat0, p1, lat1))

        add(yellow, c - 0.22, c - 0.08, a0, a1)
        add(yellow, c + 0.08, c + 0.22, a0, a1)
        for sgn in (-1, 1):
            lx = c + sgn * HALF_ROAD / 2.0
            a = a0 + 4.0
            while a + 3.0 < a1 - 4.0:
                add(white, lx - 0.07, lx + 0.07, a, a + 3.0)
                a += 7.0
            ex = c + sgn * (HALF_ROAD - 0.5)
            add(white, ex - 0.07, ex + 0.07, a0, a1)

    def _junction(self, i, j, white):
        g = self.grid
        nx, nz = self.node(i), self.node(j)
        half = HALF_ROAD
        for ax, az in DIRS:
            if not (0 <= i + ax <= g and 0 <= j + az <= g):
                continue
            d0, d1 = half + 1.2, half + 4.2
            lat = -half + 1.0
            while lat < half - 1.4:
                if ax != 0:
                    xa, xb = sorted((nx + ax * d0, nx + ax * d1))
                    white.append((xa, nz + lat, xb, nz + lat + 0.6))
                else:
                    za, zb = sorted((nz + az * d0, nz + az * d1))
                    white.append((nx + lat, za, nx + lat + 0.6, zb))
                lat += 1.2
            sgn = (-ax if ax != 0 else az) * TRAFFIC_SIDE
            l0, l1 = sorted((sgn * 0.4, sgn * (half - 0.7)))
            s0, s1 = d1 + 0.5, d1 + 1.1
            if ax != 0:
                xa, xb = sorted((nx + ax * s0, nx + ax * s1))
                white.append((xa, nz + l0, xb, nz + l1))
            else:
                za, zb = sorted((nz + az * s0, nz + az * s1))
                white.append((nx + l0, za, nx + l1, zb))

    def _markings_block(self, bi, bj):
        g = self.grid
        white, yellow = [], []
        self._seg(bi, bj, True, white, yellow)
        self._seg(bj, bi, False, white, yellow)
        junctions = [(bi, bj)]
        if bi == g - 1:
            self._seg(g, bj, True, white, yellow)
            junctions.append((g, bj))
        if bj == g - 1:
            self._seg(g, bi, False, white, yellow)
            junctions.append((bi, g))
        if bi == g - 1 and bj == g - 1:
            junctions.append((g, g))
        for (i, j) in junctions:
            self._junction(i, j, white)
        emit_markings(white, yellow)


def emit_markings(white, yellow, y=0.01):
    glEnable(GL_POLYGON_OFFSET_FILL)
    glPolygonOffset(-2.0, -2.0)
    for col, rects in (((0.93, 0.93, 0.90), white), ((0.96, 0.76, 0.10), yellow)):
        if not rects:
            continue
        glColor3f(*col)
        glBegin(GL_QUADS)
        glNormal3f(0, 1, 0)
        for (x0, z0, x1, z1) in rects:
            glVertex3f(x0, y, z0); glVertex3f(x0, y, z1); glVertex3f(x1, y, z1); glVertex3f(x1, y, z0)
        glEnd()
    glDisable(GL_POLYGON_OFFSET_FILL)


# =============================================================================
#  STRAIGHT WORLDS: endless highway + drag strip
# =============================================================================
HW_LANE = 3.8
HW_FWD = [-1.0 - HW_LANE * (k + 0.5) for k in range(4)]     # lane centres for traffic going +Z (your direction)
HW_ONC = [1.0 + HW_LANE * (k + 0.5) for k in range(2)]      # lane centres for oncoming traffic (-Z)
HW_RIGHT = -1.0 - HW_LANE * 4
HW_LEFT = 1.0 + HW_LANE * 2
HW_SEG = 240.0
DRAG_LEN = 402.3
DRAG_START = -2.4
DRAG_LANES = (-4.0, 4.0)


class StraightWorld:
    def __init__(self, kind):
        self.kind = kind
        self.bounds = None
        self.q = gluNewQuadric()
        if kind == "highway":
            self.walls = [("b", HW_RIGHT - 0.9, -1e7, HW_RIGHT, 1e7), ("b", HW_LEFT, -1e7, HW_LEFT + 0.9, 1e7)]
            self.tiles = [self._build_tile(v) for v in range(3)]
        else:
            self.walls = [("b", -10.5, -200, -9.5, 1003), ("b", 9.5, -200, 10.5, 1003),
                          ("b", -11, 1000, 11, 1003), ("b", -11, -102, 11, -100)]
            self.static = self._build_drag()

    def query(self, x, z, r):
        return self.walls

    def surface(self, x, z):
        if self.kind == "highway":
            return "road" if HW_RIGHT <= x <= HW_LEFT else "grass"
        return "road" if abs(x) < 9.5 else "grass"

    def spawn_pose(self, mode=None):
        if self.kind == "highway":
            return HW_FWD[1], 0.0, 0.0
        return DRAG_LANES[0], DRAG_START, 0.0

    def respawn_pose(self, x, z, h):
        if self.kind == "highway":
            lane = min(HW_FWD, key=lambda lx: abs(lx - x))
            return lane, z, 0.0
        return clamp(x, -8.0, 8.0), z, 0.0

    # ------------------------------------------------------------ drawing
    def draw(self, eye, look):
        z = eye[2]
        glEnable(GL_TEXTURE_2D)
        glBindTexture(GL_TEXTURE_2D, TEX["grass"])
        glColor3f(0.85, 0.95, 0.8)
        gx, z0, z1 = 900.0, z - 700.0, z + 900.0
        glBegin(GL_QUADS)
        glNormal3f(0, 1, 0)
        glTexCoord2f(-gx / 8, z0 / 8); glVertex3f(-gx, -0.4, z0)
        glTexCoord2f(gx / 8, z0 / 8); glVertex3f(gx, -0.4, z0)
        glTexCoord2f(gx / 8, z1 / 8); glVertex3f(gx, -0.4, z1)
        glTexCoord2f(-gx / 8, z1 / 8); glVertex3f(-gx, -0.4, z1)
        glEnd()
        glDisable(GL_TEXTURE_2D)
        if self.kind == "highway":
            k0 = int(math.floor(z / HW_SEG))
            for k in range(k0 - 1, k0 + 4):
                glPushMatrix()
                glTranslatef(0, 0, k * HW_SEG)
                glCallList(self.tiles[k % 3])
                glPopMatrix()
        else:
            glCallList(self.static)

    # ------------------------------------------------------------ highway tile (240 m, repeated forever)
    def _build_tile(self, variant):
        rnd = random.Random(500 + variant)
        S = HW_SEG
        lst = glGenLists(1)
        glNewList(lst, GL_COMPILE)
        x0, x1 = HW_RIGHT, HW_LEFT
        glEnable(GL_TEXTURE_2D)
        glBindTexture(GL_TEXTURE_2D, TEX["asphalt"])
        glColor3f(1, 1, 1)
        glBegin(GL_QUADS)
        glNormal3f(0, 1, 0)
        glTexCoord2f(x0 / 6, 0); glVertex3f(x0, 0, 0)
        glTexCoord2f(x1 / 6, 0); glVertex3f(x1, 0, 0)
        glTexCoord2f(x1 / 6, S / 6); glVertex3f(x1, 0, S)
        glTexCoord2f(x0 / 6, S / 6); glVertex3f(x0, 0, S)
        glEnd()
        glDisable(GL_TEXTURE_2D)
        white, yellow = [], []
        for lx in (-1.0 - HW_LANE, -1.0 - 2 * HW_LANE, -1.0 - 3 * HW_LANE, 1.0 + HW_LANE):
            zz = 3.0
            while zz < S:
                white.append((lx - 0.08, zz, lx + 0.08, zz + 3.0))
                zz += 8.0
        white.append((HW_RIGHT + 0.2, 0, HW_RIGHT + 0.4, S))
        white.append((HW_LEFT - 0.4, 0, HW_LEFT - 0.2, S))
        yellow.append((-1.35, 0, -1.2, S))
        yellow.append((1.2, 0, 1.35, S))
        emit_markings(white, yellow)
        # lamp posts on both road edges (arms reach over the lanes)
        for zz in range(20, int(S), 40):
            for edge, sgn in ((HW_RIGHT, -1), (HW_LEFT, 1)):
                px = edge + sgn * 1.7
                glColor3f(0.35, 0.37, 0.40)
                pa, pb = sorted((px - 0.15, px + 0.15))
                draw_box(pa, 0, zz - 0.15, pb, 9.2, zz + 0.15)
                aa, ab = sorted((px, px - sgn * 6.0))
                draw_box(aa, 8.9, zz - 0.07, ab, 9.05, zz + 0.07)
                glDisable(GL_LIGHTING)
                glColor3f(1.0, 0.97, 0.8)
                ha, hb = sorted((px - sgn * 5.2, px - sgn * 6.2))
                draw_box(ha, 8.8, zz - 0.25, hb, 8.9, zz + 0.25)
                glEnable(GL_LIGHTING)
        # guard rails
        for edge, sgn in ((HW_RIGHT, -1), (HW_LEFT, 1)):
            ra, rb = sorted((edge + sgn * 0.15, edge + sgn * 0.4))
            glColor3f(0.78, 0.80, 0.83)
            draw_box(ra, 0.45, 0, rb, 0.95, S)
            glColor3f(0.4, 0.4, 0.42)
            zz = 2.0
            while zz < S:
                pa, pb = sorted((edge + sgn * 0.1, edge + sgn * 0.45))
                draw_box(pa, 0, zz - 0.1, pb, 1.0, zz + 0.1)
                zz += 4.0
        # roadside trees and buildings
        for side in (-1, 1):
            edge = HW_RIGHT if side < 0 else HW_LEFT
            for _ in range(11):
                draw_tree(edge + side * rnd.uniform(5, 38), -0.4, rnd.uniform(4, S - 4),
                          rnd.uniform(3.0, 5.0), rnd.uniform(2.2, 3.6), rnd.uniform(0.0, 0.12))
            for _ in range(3):
                w, d, h = rnd.uniform(18, 36), rnd.uniform(18, 36), 7.0 * rnd.randint(2, 9)
                bx = edge + side * (rnd.uniform(58, 100) + w / 2)
                bz = rnd.uniform(d / 2 + 4, S - d / 2 - 4)
                style, tint = random_style(rnd, h)
                tbox(bx - w / 2, bz - d / 2, bx + w / 2, bz + d / 2, -0.4, h - 0.4, style, tint, rnd, h > 70)
        if variant != 1:                                    # overhead sign gantry
            gz = 120.0
            glColor3f(0.40, 0.42, 0.45)
            draw_box(HW_RIGHT - 1.4, 0, gz - 0.2, HW_RIGHT - 1.0, 7.8, gz + 0.2)
            draw_box(HW_LEFT + 1.0, 0, gz - 0.2, HW_LEFT + 1.4, 7.8, gz + 0.2)
            draw_box(HW_RIGHT - 1.4, 7.4, gz - 0.25, HW_LEFT + 1.4, 7.9, gz + 0.25)
            glColor3f(0.05, 0.45, 0.25)
            draw_box(-13, 5.4, gz - 0.2, -3, 7.4, gz - 0.1)
            glColor3f(0.95, 0.95, 0.95)
            draw_box(-12, 6.2, gz - 0.3, -4, 6.5, gz - 0.2)
        else:                                               # billboard
            glColor3f(0.35, 0.37, 0.40)
            draw_box(HW_RIGHT - 9, 0, 100, HW_RIGHT - 8.7, 9, 100.3)
            draw_box(HW_RIGHT - 15, 0, 100, HW_RIGHT - 14.7, 9, 100.3)
            glColor3f(rnd.uniform(0.7, 1.0), rnd.uniform(0.2, 0.6), 0.1)
            draw_box(HW_RIGHT - 17, 8, 99.5, HW_RIGHT - 7, 13, 99.9)
        glEndList()
        return lst

    # ------------------------------------------------------------ drag strip
    def _build_drag(self):
        rnd = random.Random(900)
        lst = glGenLists(1)
        glNewList(lst, GL_COMPILE)
        z0, z1 = -100.0, 1000.0
        glEnable(GL_TEXTURE_2D)
        glBindTexture(GL_TEXTURE_2D, TEX["asphalt"])
        glColor3f(1, 1, 1)
        glBegin(GL_QUADS)
        glNormal3f(0, 1, 0)
        glTexCoord2f(-9.5 / 6, z0 / 6); glVertex3f(-9.5, 0, z0)
        glTexCoord2f(9.5 / 6, z0 / 6); glVertex3f(9.5, 0, z0)
        glTexCoord2f(9.5 / 6, z1 / 6); glVertex3f(9.5, 0, z1)
        glTexCoord2f(-9.5 / 6, z1 / 6); glVertex3f(-9.5, 0, z1)
        glEnd()
        glDisable(GL_TEXTURE_2D)
        glEnable(GL_POLYGON_OFFSET_FILL)
        glPolygonOffset(-1.0, -1.0)
        glColor3f(0.10, 0.10, 0.11)                         # rubber on the launch area
        for lx in DRAG_LANES:
            draw_box(lx - 1.3, 0.004, -4.0, lx + 1.3, 0.006, 90.0)
        glDisable(GL_POLYGON_OFFSET_FILL)
        white = [(-0.08, zz, 0.08, zz + 3.0) for zz in range(-95, 1000, 8)]
        white += [(-9.2, z0, -9.0, z1), (9.0, z0, 9.2, z1), (-9.2, 0.0, 9.2, 0.45)]
        # finish line checker
        emit_markings(white, [])
        for row in range(2):
            for col in range(32):
                c = 0.05 if (row + col) % 2 else 0.95
                glColor3f(c, c, c)
                xa = -9.6 + col * 0.6
                draw_box(xa, 0.012, DRAG_LEN + row * 0.6, xa + 0.6, 0.016, DRAG_LEN + row * 0.6 + 0.6)
        # finish gantry with banner
        glColor3f(0.45, 0.47, 0.5)
        draw_box(-11.2, 0, DRAG_LEN - 0.3, -10.6, 9, DRAG_LEN + 0.3)
        draw_box(10.6, 0, DRAG_LEN - 0.3, 11.2, 9, DRAG_LEN + 0.3)
        draw_box(-11.2, 8.4, DRAG_LEN - 0.3, 11.2, 9.0, DRAG_LEN + 0.3)
        for row in range(2):
            for col in range(36):
                c = 0.05 if (row + col) % 2 else 0.95
                glColor3f(c, c, c)
                xa = -10.8 + col * 0.6
                draw_box(xa, 6.8 + row * 0.8, DRAG_LEN - 0.35, xa + 0.6, 7.6 + row * 0.8, DRAG_LEN - 0.3)
        # side walls, distance boards
        for side in (-1, 1):
            ra, rb = sorted((side * 9.5, side * 10.5))
            for zz in range(-100, 1000, 8):
                glColor3f(*((0.9, 0.9, 0.9) if (zz // 8) % 2 else (0.85, 0.15, 0.12)))
                draw_box(ra, 0, zz, rb, 1.0, zz + 8)
            for dist, col in ((100, (0.9, 0.2, 0.2)), (200, (0.2, 0.5, 0.9)), (300, (0.95, 0.75, 0.1))):
                glColor3f(*col)
                ba, bb = sorted((side * 11.0, side * 11.2))
                draw_box(ba, 1.3, dist - 0.8, bb, 3.3, dist + 0.8)
        # grandstands
        for side in (-1, 1):
            for step in range(8):
                xa, xb = sorted((side * (14 + step * 2), side * (16 + step * 2)))
                glColor3f(*((0.55, 0.55, 0.6) if step % 2 else (0.45, 0.45, 0.5)))
                draw_box(xa, 0, 60, xb, 1.0 + step * 0.9, 320)
                for _ in range(16):
                    zz = rnd.uniform(62, 318)
                    glColor3f(rnd.random() * 0.9 + 0.1, rnd.random() * 0.8 + 0.1, rnd.random() * 0.8 + 0.1)
                    xm = (xa + xb) / 2
                    draw_box(xm - 0.25, 1.0 + step * 0.9, zz - 0.25, xm + 0.25, 1.9 + step * 0.9, zz + 0.25)
        # floodlight towers
        for zz in range(0, 1000, 150):
            for side in (-1, 1):
                glColor3f(0.35, 0.37, 0.4)
                draw_box(side * 12.0 - 0.2, 0, zz - 0.2, side * 12.0 + 0.2, 16, zz + 0.2)
                glDisable(GL_LIGHTING)
                glColor3f(1.0, 0.98, 0.85)
                draw_box(side * 12.0 - 0.9, 16, zz - 0.5, side * 12.0 + 0.9, 16.5, zz + 0.5)
                glEnable(GL_LIGHTING)
        # end barrier + skyline
        for xx in range(-11, 11, 2):
            glColor3f(*((0.9, 0.9, 0.9) if (xx // 2) % 2 else (0.85, 0.15, 0.12)))
            draw_box(xx, 0, 1000, xx + 2, 1.6, 1003)
        for _ in range(16):
            side = rnd.choice((-1, 1))
            w, d, h = rnd.uniform(20, 40), rnd.uniform(20, 40), 7.0 * rnd.randint(3, 12)
            bx = side * rnd.uniform(90, 170)
            bz = rnd.uniform(-60, 980)
            style, tint = random_style(rnd, h)
            tbox(bx - w / 2, bz - d / 2, bx + w / 2, bz + d / 2, -0.4, h, style, tint, rnd, h > 70)
        for _ in range(40):
            side = rnd.choice((-1, 1))
            draw_tree(side * rnd.uniform(40, 80), -0.4, rnd.uniform(-60, 980), rnd.uniform(3.0, 5.0),
                      rnd.uniform(2.2, 3.4), rnd.uniform(0.0, 0.12))
        glEndList()
        return lst


def draw_drag_tree(stage, green_lit, foul=False):
    """Christmas-tree starting lights. stage = number of amber lights on (0-3)."""
    glColor3f(0.2, 0.2, 0.22)
    draw_box(-0.3, 0, 8.0, 0.3, 4.4, 8.6)
    draw_box(-3.4, 2.0, 7.95, 3.4, 4.4, 8.05)
    draw_box(-3.4, 2.0, 8.55, 3.4, 4.4, 8.65)
    glDisable(GL_LIGHTING)
    for lane_x in (-1.4, 1.4):
        for k in range(5):
            y = 4.05 - k * 0.42
            if k < 3:
                on, col = k < stage, (1.0, 0.75, 0.05)
            elif k == 3:
                on, col = green_lit, (0.1, 1.0, 0.2)
            else:
                on, col = foul, (1.0, 0.1, 0.1)
            c = col if on else (0.13, 0.13, 0.14)
            glColor3f(*c)
            draw_box(lane_x - 0.2, y - 0.14, 7.9, lane_x + 0.2, y + 0.14, 7.95)
            draw_box(lane_x - 0.2, y - 0.14, 8.65, lane_x + 0.2, y + 0.14, 8.70)
    glEnable(GL_LIGHTING)


# =============================================================================
#  PLAYER CAR  (physics + gearbox + engine state used for the sound)
# =============================================================================
class KeysOff:
    """Used when the player is not allowed to drive (countdown, results ...)."""
    def __getitem__(self, k):
        return False


NO_KEYS = KeysOff()


class SlotKeys:
    """Translates one player's own keys into the keys the physics code reads (W/A/S/D, arrows, space, shift)."""
    def __init__(self, raw, mapping):
        self.raw, self.map = raw, mapping

    def __getitem__(self, k):
        ks = self.map.get(k)
        if not ks:
            return False
        raw = self.raw
        for x in ks:
            if raw[x]:
                return True
        return False


def _slot_map(up, down, left, right, brake, boost, horn):
    return {pygame.K_w: (up,), pygame.K_UP: (up,), pygame.K_s: (down,), pygame.K_DOWN: (down,),
            pygame.K_a: (left,), pygame.K_LEFT: (left,), pygame.K_d: (right,), pygame.K_RIGHT: (right,),
            pygame.K_SPACE: brake, pygame.K_LSHIFT: (boost,), pygame.K_RSHIFT: (boost,), pygame.K_h: (horn,)}


SLOT_KEYMAPS = [
    _slot_map(pygame.K_w, pygame.K_s, pygame.K_a, pygame.K_d, (pygame.K_SPACE,), pygame.K_LSHIFT, pygame.K_x),
    _slot_map(pygame.K_UP, pygame.K_DOWN, pygame.K_LEFT, pygame.K_RIGHT, (pygame.K_RCTRL, pygame.K_KP0),
              pygame.K_RSHIFT, pygame.K_SLASH),
    _slot_map(pygame.K_i, pygame.K_k, pygame.K_j, pygame.K_l, (pygame.K_u,), pygame.K_o, pygame.K_n),
    _slot_map(pygame.K_t, pygame.K_g, pygame.K_f, pygame.K_h, (pygame.K_v,), pygame.K_b, pygame.K_PERIOD),
]
# the P1 map must not react to the arrow keys / right shift
SLOT_KEYMAPS[0][pygame.K_UP] = ()
SLOT_KEYMAPS[0][pygame.K_DOWN] = ()
SLOT_KEYMAPS[0][pygame.K_LEFT] = ()
SLOT_KEYMAPS[0][pygame.K_RIGHT] = ()
SLOT_KEYMAPS[0][pygame.K_RSHIFT] = ()
def _plane_map(up, down, left, right, brake, boost, horn):
    """Pilots in multiplayer: throttle is automatic, the 'gas' and 'brake' keys of each player pitch the plane."""
    return {pygame.K_w: (), pygame.K_s: (), pygame.K_UP: (up,), pygame.K_DOWN: (down,),
            pygame.K_a: (left,), pygame.K_LEFT: (left,), pygame.K_d: (right,), pygame.K_RIGHT: (right,),
            pygame.K_SPACE: brake, pygame.K_LSHIFT: (boost,), pygame.K_RSHIFT: (boost,), pygame.K_h: (horn,)}


PLANE_KEYMAPS = [
    _plane_map(pygame.K_w, pygame.K_s, pygame.K_a, pygame.K_d, (pygame.K_SPACE,), pygame.K_LSHIFT, pygame.K_x),
    _plane_map(pygame.K_UP, pygame.K_DOWN, pygame.K_LEFT, pygame.K_RIGHT, (pygame.K_RCTRL, pygame.K_KP0), pygame.K_RSHIFT, pygame.K_SLASH),
    _plane_map(pygame.K_i, pygame.K_k, pygame.K_j, pygame.K_l, (pygame.K_u,), pygame.K_o, pygame.K_n),
    _plane_map(pygame.K_t, pygame.K_g, pygame.K_f, pygame.K_h, (pygame.K_v,), pygame.K_b, pygame.K_PERIOD),
]
PLANE_HELP = ("W nose down   S nose up   A / D bank   L-SHIFT boost",
              "UP nose down   DOWN nose up   LEFT / RIGHT bank   R-SHIFT boost",
              "I nose down   K nose up   J / L bank   O boost",
              "T nose down   G nose up   F / H bank   B boost")
MP_COLS = ((1.0, 0.35, 0.35), (0.35, 0.65, 1.0), (0.4, 0.9, 0.45), (1.0, 0.85, 0.25))
MP_NAMES = ("P1", "P2", "P3", "P4")
MP_CTRL = ("W A S D   SPACE brake   L-SHIFT nitro   R respawn",
           "ARROWS   R-CTRL brake   R-SHIFT nitro   ENTER respawn",
           "I J K L   U brake   O nitro   Y respawn",
           "T F G H   V brake   B nitro   Z respawn")
MP_HELP = (["W/S gas - brake", "A/D steer", "SPACE handbrake", "L-SHIFT nitro", "R respawn"],
           ["UP/DOWN gas - brake", "LEFT/RIGHT steer", "R-CTRL handbrake", "R-SHIFT nitro", "ENTER respawn"],
           ["I/K gas - brake", "J/L steer", "U handbrake", "O nitro", "Y respawn"],
           ["T/G gas - brake", "F/H steer", "V handbrake", "B nitro", "Z respawn"])
RESPAWN_KEYS = {pygame.K_r: 0, pygame.K_RETURN: 1, pygame.K_y: 2, pygame.K_z: 3}


def gear_frac(n, g):
    """Top speed of gear g as a fraction of the car's top speed."""
    if n <= 1:
        return 1.0
    return 0.18 + 0.82 * ((g - 1) / float(n - 1)) ** 0.85


class PlayerCar:
    air = False                                                # airborne after a ramp (road trip worlds)
    vy = air_t = air_pitch = air_roll = air_yaw = air_h0 = _ah = air_peak = air_x0 = air_z0 = _gv = 0.0
    _pg = None
    climb = climb_t = crush_pitch = crush_roll = _cr_t = 0.0          # monster truck: lift / tilt while driving over vehicles
    drift_mode = False               # B key: slippery rear wheels, easy sideways drifts
    speed = 0.0                      # lets other cars treat a player as a "traffic car" when bumping
    out = False                      # knocked out of a multiplayer round
    out_reason = ""
    crash_cd = 0.0

    def circles(self):
        hl = max(0.0, self.model["L"] * 0.5 - 0.9)
        fx, fz = math.sin(self.h), math.cos(self.h)
        return ((self.x + fx * hl, self.z + fz * hl), (self.x - fx * hl, self.z - fz * hl))

    def __init__(self):
        self.mi = 0
        self.color = COLORS[CAR_MODELS[0]["color"]][1]
        self.manual = False          # manual gearbox (drag race)
        self.hold = False            # staged at the start line (rev but don't move)
        self.autobrake = False
        self.x = self.z = self.h = 0.0
        self.damage = 0.0            # 0 (mint) .. 1 (wrecked)
        self.reset_motion()

    @property
    def model(self):
        return tuned_model(self.mi, None, int(min(self.damage, 0.999) * 5.0))

    def set_car(self, mi, color):
        changed = mi != self.mi
        self.mi, self.color = mi, color
        self.gear = 1
        if changed:                                   # new vehicle: start from a standstill on the ground
            self.vx = self.vz = self.vf = 0.0
            self.y = self.vy = self.sp = self.thr_set = 0.0
            self.roll = self.pitch = self.pit = 0.0

    def place(self, pose):
        self.x, self.z, self.h = pose
        self.climb = self.climb_t = self.crush_pitch = self.crush_roll = 0.0
        self.air, self.vy, self._pg, self._gv = False, 0.0, None, 0.0
        self.air_pitch = self.air_roll = 0.0
        self.reset_motion()

    def reset_motion(self):
        self.vx = self.vz = self.vf = 0.0
        self.y = 0.0
        self.steer = self.yaw = 0.0
        self.spin = 0.0
        self.roll = self.pitch = 0.0
        self.prev_vf = 0.0
        self.braking = False
        self.nitro = 1.0
        self.boosting = False
        self.impact = 0.0
        self.gear = 1
        self.rn = 0.0                # engine speed 0 (idle) .. 1 (redline)
        self.thr = 0.0
        self.prev_thr = 0.0
        self.shift_t = self.perfect_t = self.launch_t = 0.0
        self.launch_mult = 1.0
        self.spool = 0.0
        self.backfire_cd = 0.0
        self.events = []             # 'shift', 'perfect', 'bov', 'backfire' ... (read by the Game)
        self.slip = 0.0
        self.drifting = False
        self.burnout = False
        self.stunt_events = []       # finished jumps (air time, flips, rolls, spins), read by the stunt modes
        self.crushed = []            # vehicles this monster truck has just driven over (read by the game modes)
        self.last_hit = None
        self.hit_pt = (0.0, 0.0)
        self.surf = "road"
        self.vy = 0.0                # plane: climb rate
        self.sp = 0.0                # plane: airspeed
        self.pit = 0.0               # plane: nose angle (degrees, + = nose up)
        self.thr_set = 0.0           # plane: throttle lever 0..1
        self.prop = 0.0              # plane: propeller angle
        self.stalling = False

    def respawn(self, world):
        self.place(world.respawn_pose(self.x, self.z, self.h))

    # ------------------------------------------------------------------ gearbox
    def _shift(self, d):
        n = self.model["gears"]
        ng = int(clamp(self.gear + d, 1, n))
        if ng == self.gear:
            return None
        rn = self.rn
        self.gear = ng
        self.shift_t = 0.15
        self.events.append("shift")
        if d > 0 and self.thr > 0.5 and rn > 0.8 and self.model["flame"]:
            self.events.append("backfire")
        return rn

    def shift_up(self):
        if not self.manual or self.shift_t > 0 or self.hold:
            return
        rn = self._shift(1)
        if rn is None:
            return
        if 0.82 <= rn <= 0.99:
            self.perfect_t = 1.6
            self.events.append("perfect")
        elif rn < 0.6:
            self.events.append("early")

    def shift_down(self):
        if self.manual and self.shift_t <= 0 and not self.hold:
            self._shift(-1)

    def release_hold(self):
        """Launch! The engine speed at this moment decides how good the start is."""
        self.hold = False
        r = self.rn
        if 0.60 <= r <= 0.84:
            self.launch_mult, self.launch_t = 1.18, 1.6
            self.events.append("perfect_launch")
        elif r > 0.84:
            self.launch_mult, self.launch_t = 0.80, 1.0
            self.events.append("wheelspin")
        else:
            self.launch_mult, self.launch_t = 0.92 + 0.08 * (r / 0.6), 0.8

    def _gearbox(self, dt, vf, up):
        m = self.model
        n = m["gears"]
        self.shift_t = max(0.0, self.shift_t - dt)
        self.perfect_t = max(0.0, self.perfect_t - dt)
        self.launch_t = max(0.0, self.launch_t - dt)
        av = abs(vf)
        if n <= 1:                                                   # electric motor
            self.rn += (clamp(av / m["vmax"], 0.0, 1.0) - self.rn) * min(1.0, 8.0 * dt)
            return
        if not self.manual and self.shift_t <= 0:
            sig = av / (m["vmax"] * gear_frac(n, self.gear))
            if self.gear < n and sig > 0.93 and up:
                self._shift(1)
            elif self.gear > 1 and av < m["vmax"] * gear_frac(n, self.gear - 1) * 0.62:
                self._shift(-1)
        if not self.manual and self.gear > 1 and av < 1.5:
            self.gear = 1
        sig = av / (m["vmax"] * gear_frac(n, self.gear))
        free = (0.10 + 0.62 * self.thr) * clamp((0.30 - sig) / 0.30, 0.0, 1.0)   # clutch slip at low speed
        target = max(clamp(sig, 0.0, 1.0), free)
        if self.shift_t > 0:
            target *= 0.8
        self.rn += (target - self.rn) * min(1.0, (14.0 if target > self.rn else 7.0) * dt)

    # ------------------------------------------------------------------ main update
    def update(self, dt, keys, world, traffic, enabled=True):
        m = self.model
        if not enabled:
            keys = NO_KEYS
        up = keys[pygame.K_w] or keys[pygame.K_UP]
        down = keys[pygame.K_s] or keys[pygame.K_DOWN]
        left = keys[pygame.K_a] or keys[pygame.K_LEFT]
        right = keys[pygame.K_d] or keys[pygame.K_RIGHT]
        hand = keys[pygame.K_SPACE]
        boost = keys[pygame.K_LSHIFT] or keys[pygame.K_RSHIFT]
        if self.autobrake:
            up, down = False, True
        self.thr += ((1.0 if up else 0.0) - self.thr) * min(1.0, 12.0 * dt)
        self.events_age = 0

        # ---- staged at a drag-strip start line: rev the engine, car does not move ----
        if self.hold:
            target = clamp(0.10 + 0.88 * self.thr, 0.0, 1.0)
            self.rn += (target - self.rn) * min(1.0, 10.0 * dt)
            if self.rn > 0.985:
                self.rn = 0.93                                      # rev limiter bounce
            self.vx = self.vz = self.vf = 0.0
            self.burnout = self.thr > 0.8
            self.boosting = False
            self.slip = 0.0
            self.drifting = False
            self.braking = False
            self.impact = 0.0
            self.prev_thr = self.thr
            return

        if m["cat"] == "plane":
            self._update_plane(dt, keys, world, traffic, boost)
            return

        fx, fz = math.sin(self.h), math.cos(self.h)
        sp = math.hypot(self.vx, self.vz)
        vf = self.vx * fx + self.vz * fz

        # ---- steering (bicycle model, smaller angle at speed) ----
        steer_in = (1.0 if right else 0.0) - (1.0 if left else 0.0)
        lim = 0.62 * m["steer"] / (1.0 + (sp / 10.0) ** 1.8)
        rate = 3.2 if steer_in != 0 else 5.0
        self.steer += clamp(steer_in * lim - self.steer, -rate * dt, rate * dt)
        yaw = -(vf / m["wb"]) * math.tan(self.steer)
        amax = 30.0 * (m["grip"] / 7.5)
        if hand:
            yaw *= 1.35
            amax *= 1.6
        elif self.drift_mode:                                        # tail-happy: turns hard and the rear swings out
            yaw *= 1.45
            amax *= 1.8
        if abs(vf) > 1.0:
            ly = amax / abs(vf)
            yaw = clamp(yaw, -ly, ly)
        self.yaw = yaw
        self.h += yaw * dt

        fx, fz = math.sin(self.h), math.cos(self.h)
        rx, rz = -fz, fx
        vf = self.vx * fx + self.vz * fz
        vr = self.vx * rx + self.vz * rz

        # ---- surface ----
        surf = world.surface(self.x, self.z)
        self.surf = surf
        extra = {"road": 0.0, "sidewalk": 1.5, "grass": 4.0, "rough": 0.6, "dirt": 1.4, "snow": 0.9, "meadow": 1.5, "sand": 1.8, "ice": 0.5, "mud": 2.2}[surf]
        vlimit = {"road": 1.0, "sidewalk": 0.8, "grass": 0.45, "rough": 0.85, "dirt": 0.72, "snow": 0.85, "meadow": 0.75, "sand": 0.62, "ice": 0.85, "mud": 0.55}[surf]
        monster = m.get("kind") == "monster"
        if monster:                                                  # huge tyres: rough ground and grass are no problem
            extra *= 0.15
            vlimit = max(vlimit, 0.95)

        # ---- gearbox / engine ----
        self._gearbox(dt, vf, up)
        n = m["gears"]
        self.boosting = bool(boost and up and self.nitro > 0.02)
        vmax = m["vmax"] * (1.25 if self.boosting else 1.0) * vlimit
        pf = 1.0 if n <= 1 else 0.6 + 0.4 * math.sin(clamp(self.rn, 0.0, 0.75) / 0.75 * math.pi / 2)
        lim_f = 1.0
        if n > 1 and self.gear < n and vf > m["vmax"] * gear_frac(n, self.gear) * 0.995:
            lim_f = 0.12                                             # rev limiter: shift up!
        mult = pf * lim_f * (0.0 if self.shift_t > 0 else 1.0)
        if self.perfect_t > 0:
            mult *= 1.18
        if self.launch_t > 0:
            mult *= self.launch_mult

        acc = 0.0
        if up:
            if vf < -0.5:
                acc = m["brake"]
            else:
                acc = m["accel"] * (1.7 if self.boosting else 1.0) * mult * max(0.0, 1.0 - (max(vf, 0.0) / vmax) ** 2)
        if down:
            if vf > 0.5:
                acc = -m["brake"]
            else:
                acc = -m["accel"] * 0.5 * max(0.0, 1.0 - (max(-vf, 0.0) / (m["vmax"] * 0.28)) ** 2)
        if world.kind == "terrain":                                  # hills: gravity pulls you down slopes
            sl = world.slope(self.x, self.z, self.h)
            acc -= 9.8 * sl * (0.2 if monster else 0.8)
            self.slope_deg = getattr(self, "slope_deg", 0.0) + (clamp(-math.degrees(math.atan(sl)), -35.0, 35.0) - getattr(self, "slope_deg", 0.0)) * min(1.0, 8.0 * dt)
        self.braking = bool((down and vf > 0.5) or hand)
        res = (0.35 + extra + 0.0006 * vf * abs(vf)) * dt
        vf += acc * dt
        if vf > 0:
            vf = max(0.0, vf - res)
        elif vf < 0:
            vf = min(0.0, vf + res)
        if vf > vmax:
            vf -= (vf - vmax) * 1.2 * dt
        if hand:
            vf -= math.copysign(min(abs(vf), 7.0 * dt), vf)
        if self.boosting:
            self.nitro = max(0.0, self.nitro - 0.33 * (1.0 - 0.12 * m.get("nzl", 0)) * dt)
        else:
            self.nitro = min(1.0, self.nitro + 0.10 * (1.0 + 0.30 * m.get("nzl", 0)) * dt)

        # ---- turbo spool, blow-off valve, lift-off backfire ----
        self.backfire_cd = max(0.0, self.backfire_cd - dt)
        if m["turbo"]:
            tgt = self.thr * (0.3 + 0.7 * self.rn)
            self.spool += (tgt - self.spool) * min(1.0, (1.4 if tgt > self.spool else 3.0) * dt)
            if self.prev_thr > 0.7 and self.thr < 0.45 and self.spool > 0.45:
                self.events.append("bov")
        if m["flame"] and self.prev_thr > 0.8 and self.thr < 0.3 and self.rn > 0.55 and self.backfire_cd <= 0:
            self.events.append("backfire")
            self.backfire_cd = 0.8
        self.prev_thr = self.thr

        # ---- tyre grip ----
        self.slip = abs(vr)
        self.drifting = self.slip > (2.0 if self.drift_mode else 3.0) and abs(vf) > 8.0
        self.burnout = bool(self.thr > 0.9 and abs(vf) < 7.0 and acc > 6.0 and surf == "road")
        grip = m["grip"] * (0.18 if hand else 0.16 if self.drift_mode else 1.0) * {"grass": 0.65, "dirt": 0.72, "rough": 0.88, "snow": 0.5, "meadow": 0.78, "sand": 0.68, "ice": 0.35, "mud": 0.6}.get(surf, 1.0)
        vr *= math.exp(-grip * dt)

        self.vx = fx * vf + rx * vr
        self.vz = fz * vf + rz * vr
        self.x += self.vx * dt
        self.z += self.vz * dt

        self.impact = 0.0
        self.last_hit = None
        self.collide(world, traffic)

        # ---- visual motion ----
        vf = self.vx * fx + self.vz * fz
        a_long = (vf - self.prev_vf) / max(dt, 1e-4)
        self.prev_vf = vf
        self.vf = vf
        k = min(1.0, 8.0 * dt)
        if m["cat"] == "bike":                                       # bikes lean INTO the corner, pop wheelies
            lean = -math.degrees(math.atan2(self.yaw * vf, 9.8)) * m["lean"]
            self.roll += (clamp(lean, -42.0, 42.0) - self.roll) * min(1.0, 6.0 * dt)
            self.pitch += (clamp(-a_long * m["pitch_k"], -11.0, 4.0) - self.pitch) * k
        else:
            self.roll += (clamp(self.yaw * vf * 0.12, -4.5, 4.5) - self.roll) * k
            self.pitch += (clamp(-a_long * 0.12, -3.5, 3.5) - self.pitch) * k
        self.spin += math.degrees(vf * dt / m["wr"])
        ty = (0.0 if surf == "road" else CURB) + self.climb
        if world.kind == "terrain":
            gnd = world.height(self.x, self.z) + world.bump(self.x, self.z, surf)
            self._terrain_y(dt, keys, gnd + self.climb, gnd, monster)
            return
        if world.kind != "city":
            ty = 0.0
        self.y += (ty - self.y) * min(1.0, 14.0 * dt)

    def _terrain_y(self, dt, keys, ty, gnd, monster):
        """Follow the ground, but fly when it falls away (ramps, crests). In the air W/S flip and A/D roll."""
        pg, self._pg = self._pg, gnd
        if pg is None or dt <= 0.0:
            self.y += (ty - self.y) * min(1.0, 22.0 * dt)
            return
        gv = (gnd - pg) / dt
        if not self.air:
            if abs(self.vf) > 14.0 and self._gv > 4.5 and gv < self._gv * 0.4 and self.y >= ty - 0.6:
                self.air, self.vy, self.air_t = True, clamp(self._gv, 0.0, 22.0), 0.0
                self.air_pitch = self.air_roll = self.air_yaw = 0.0
                self.air_h0 = self._ah = self.h
                self.air_x0, self.air_z0, self.air_peak = self.x, self.z, self.y
            else:
                self.y += (ty - self.y) * min(1.0, (45.0 if monster else 22.0) * dt)
            self._gv += (gv - self._gv) * 0.5
            return
        self.vy -= 24.0 * dt
        self.y += self.vy * dt
        self.air_t += dt
        self.air_peak = max(self.air_peak, self.y)
        self.air_yaw += wrap_angle(self.h - self._ah)
        self._ah = self.h
        # S / brake = backflip, SPACE = frontflip, SHIFT + A / D = barrel roll (W stays free for the throttle)
        fw = (1.0 if keys[pygame.K_SPACE] else 0.0) - (1.0 if (keys[pygame.K_s] or keys[pygame.K_DOWN]) else 0.0)
        rl = 0.0
        if keys[pygame.K_LSHIFT] or keys[pygame.K_RSHIFT]:
            rl = (1.0 if (keys[pygame.K_d] or keys[pygame.K_RIGHT]) else 0.0) - (1.0 if (keys[pygame.K_a] or keys[pygame.K_LEFT]) else 0.0)
        self.air_pitch += 230.0 * dt * fw
        self.air_roll += 230.0 * dt * rl
        if self.y <= ty:                                                   # touchdown
            d_p = abs(((self.air_pitch + 180.0) % 360.0) - 180.0)
            d_r = abs(((self.air_roll + 180.0) % 360.0) - 180.0)
            clean = d_p < 45.0 and d_r < 45.0
            self.stunt_events.append(dict(
                t=self.air_t, flips=int((abs(self.air_pitch) + 70.0) // 360.0), rolls=int((abs(self.air_roll) + 70.0) // 360.0),
                spins=int((abs(math.degrees(self.air_yaw)) + 70.0) // 360.0), pdir=1 if self.air_pitch > 0 else -1, clean=clean,
                height=self.air_peak - ty, dist=math.hypot(self.x - self.air_x0, self.z - self.air_z0), hard=-self.vy))
            if len(self.stunt_events) > 20:
                del self.stunt_events[:10]
            self.air, self.y, self.vy, self._gv = False, ty, 0.0, 0.0
            self.air_pitch = self.air_roll = 0.0
            if not clean:
                self.vx *= 0.6
                self.vz *= 0.6

    # ------------------------------------------------------------------ aeroplane flight model
    def _update_plane(self, dt, keys, world, traffic, boost):
        m = self.model
        g = 9.8
        tu, td = keys[pygame.K_w], keys[pygame.K_s]
        left = keys[pygame.K_a] or keys[pygame.K_LEFT]
        right = keys[pygame.K_d] or keys[pygame.K_RIGHT]
        pull, push = keys[pygame.K_DOWN], keys[pygame.K_UP]          # stick back = nose up
        hand = keys[pygame.K_SPACE]
        if self.autobrake:
            tu, td, hand = False, True, True
        vlift, vmax = m["vlift"], m["vmax"]
        self.thr_set = clamp(self.thr_set + ((1.0 if tu else 0.0) - (1.0 if td else 0.0)) * 0.7 * dt, 0.0, 1.0)
        self.thr += (self.thr_set - self.thr) * min(1.0, 5.0 * dt)
        self.boosting = bool(boost and self.thr_set > 0.4 and self.nitro > 0.02)
        if self.boosting:
            self.nitro = max(0.0, self.nitro - 0.25 * (1.0 - 0.12 * m.get("nzl", 0)) * dt)
        else:
            self.nitro = min(1.0, self.nitro + 0.10 * (1.0 + 0.30 * m.get("nzl", 0)) * dt)
        sp = self.sp
        on_ground = self.y <= 0.02 and self.vy <= 0.5
        steer_in = (1.0 if right else 0.0) - (1.0 if left else 0.0)

        # ---- engine, drag, brakes
        top = vmax * (1.3 if self.boosting else 1.0)
        thrust = m["accel"] * self.thr * (1.6 if self.boosting else 1.0)
        acc = thrust - (m["accel"] / (vmax * vmax)) * sp * abs(sp)
        gamma = math.radians(self.pit)
        if not on_ground:
            acc -= g * math.sin(gamma) * 0.55
            if hand:
                acc -= 4.5                                            # air brake
        else:
            acc -= 0.5 + (m["brake"] * 0.55 if (hand or (td and self.thr_set < 0.05)) else 0.0) * (1.0 if sp > 0.5 else 0.0)
        sp = max(0.0, sp + acc * dt)
        self.braking = bool(hand or (td and on_ground))
        self.stalling = False

        yaw = 0.0
        if on_ground:
            # taxi / take-off run: steer with the nose wheel, rotate when fast enough
            yaw = -steer_in * 0.9 * m["steer"] * clamp(sp / 6.0, 0.0, 1.0) / (1.0 + (sp / 16.0) ** 2)
            self.roll += (0.0 - self.roll) * min(1.0, 6.0 * dt)
            if pull and sp >= vlift * 0.85:
                self.pit += 26.0 * dt
            else:
                self.pit += (0.0 - self.pit) * min(1.0, 6.0 * dt)
            self.pit = clamp(self.pit, 0.0, 20.0)
            if self.pit > 4.0 and sp >= vlift * 0.9:                  # lift-off
                self.vy = max(self.vy, sp * math.sin(math.radians(self.pit)))
                self.y = 0.05
            self.vy = 0.0 if self.y <= 0.02 else self.vy
            self.steer += (steer_in * 0.5 - self.steer) * min(1.0, 8.0 * dt)
            self.h += yaw * dt
            hs = sp
            self.surf = "road"
        else:
            # flight
            auth = clamp(sp / vlift, 0.0, 1.4)
            cmd = (1.0 if pull else 0.0) - (1.0 if push else 0.0)
            if cmd:
                self.pit += cmd * 36.0 * (m["steer"] ** 0.5) * auth * dt
            else:
                self.pit += (2.0 - self.pit) * min(1.0, 0.9 * dt)    # self-levelling
            stall_v = vlift * 0.78
            sink = 0.0
            if sp < stall_v:                                          # stall: nose drops, plane sinks
                f = 1.0 - sp / stall_v
                self.pit -= f * 42.0 * dt
                sink = f * 28.0
                self.stalling = self.y > 3.0
            self.pit = clamp(self.pit, -65.0, 65.0)
            gamma = math.radians(self.pit)
            vy_t = sp * math.sin(gamma) - sink
            self.vy += (vy_t - self.vy) * min(1.0, 3.0 * dt)
            self.y += self.vy * dt
            bank_max = 52.0 * clamp(m["steer"], 0.6, 1.3)
            self.roll += (steer_in * bank_max - self.roll) * min(1.0, (2.2 + 1.6 * m["steer"]) * dt)
            yaw = -g * math.tan(math.radians(self.roll)) / max(sp, 14.0) * 0.9
            self.h += yaw * dt
            if self.y > 320.0:
                self.y, self.vy = 320.0, min(self.vy, 0.0)
                self.pit = min(self.pit, 0.0)
            hs = sp * math.cos(gamma)
            self.steer *= 0.9
            self.surf = "air"
            if self.y <= 0.0:                                         # touch-down
                hard = self.vy < -9.0 or abs(self.roll) > 30.0 or self.pit < -18.0
                if hard:
                    self.impact = max(self.impact, min(25.0, abs(self.vy) * 1.3 + 4.0))
                    self.last_hit = "ground"
                    self.hit_pt = (self.x, self.z)
                    sp *= 0.55
                self.y, self.vy = 0.0, 0.0
                self.pit = 0.0
                self.roll *= 0.3
        self.yaw = yaw
        fx, fz = math.sin(self.h), math.cos(self.h)
        self.sp = sp
        self.vx, self.vz = fx * hs, fz * hs
        self.x += self.vx * dt
        self.z += self.vz * dt
        imp, hit = (self.impact if self.last_hit == "ground" else 0.0), self.last_hit
        self.impact = 0.0
        self.last_hit = None
        self.collide(world, traffic)
        if self.last_hit is None and hit == "ground":
            self.impact, self.last_hit = imp, hit
        if self.last_hit is not None and self.y > 1.2:               # clipped a rooftop: lose some speed
            self.sp *= 0.985
        # ---- gauges / visuals
        self.vf = sp
        self.prev_vf = sp
        self.slip = 0.0
        self.drifting = False
        self.burnout = False
        self.rn = clamp(0.10 + 0.90 * (0.65 * self.thr + 0.35 * sp / vmax) + (0.08 if self.boosting else 0.0), 0.0, 1.0)
        self.prev_thr = self.thr
        self.pitch = -self.pit
        self.spin += math.degrees(sp * dt / m["wr"]) if self.y < 0.3 else 0.0
        self.prop = (self.prop + (420.0 + 2600.0 * self.thr) * dt) % 360.0
        if m["snd"]["kind"] == "jet":
            self.prop = 0.0

    # ------------------------------------------------------------------ collisions
    def _bounce(self, nx, nz, off, e=0.25):
        vn = self.vx * nx + self.vz * nz
        impact = 0.0
        if vn < 0:
            impact = -vn
            self.vx -= (1 + e) * vn * nx
            self.vz -= (1 + e) * vn * nz
            self.vx *= 0.985
            self.vz *= 0.985
            nr = nx * (-math.cos(self.h)) + nz * math.sin(self.h)
            self.h -= nr * off * min(impact, 12.0) * 0.01
        return impact

    def _hit(self, impact, kind, cx, cz, nx, nz, r):
        if impact > self.impact:
            self.impact = impact
            self.last_hit = kind
            self.hit_pt = (cx - nx * r, cz - nz * r)

    def collide(self, world, traffic):
        m = self.model
        r = m.get("cr", m["W"] * 0.5 * 0.95 + 0.04)
        hl = max(0.0, m["L"] * 0.5 - 0.75)
        nc = max(3, int(math.ceil(2.0 * hl / (2.0 * r))) + 1)         # long trucks get more collision circles
        offs = [hl - 2.0 * hl * i / (nc - 1) for i in range(nc)]
        bounds = world.bounds
        lo = hi = 0.0
        if bounds:
            lo, hi = bounds[0] + 0.7 + r, bounds[1] - 0.7 - r
        gy = world.height(self.x, self.z) if world.kind == "terrain" else 0.0
        ry = self.y - gy - self.climb                              # height above the ground (hills do not count as flying)
        crusher = m.get("kind") == "monster"
        # monster truck: ease up onto whatever it is driving over, tilting nose up / down and sideways
        self.climb += (self.climb_t - self.climb) * 0.40
        self.crush_pitch += (-clamp((self.climb_t - self.climb) * 14.0, -20.0, 20.0) - self.crush_pitch) * 0.25
        self.crush_roll += (self._cr_t - self.crush_roll) * 0.2
        self.climb_t = self._cr_t = 0.0
        for off in offs:
            fx, fz = math.sin(self.h), math.cos(self.h)
            cx, cz = self.x + fx * off, self.z + fz * off
            for col in world.query(cx, cz, r):
                if ry > 1.2:                                           # flying: pass over low things
                    topc = col[5] if (col[0] == "b" and len(col) > 5) else 14.0
                    if ry > topc + 1.0:
                        continue
                if col[0] == "b":
                    hit = circle_vs_aabb(cx, cz, r, col[1], col[2], col[3], col[4])
                else:
                    dx, dz = cx - col[1], cz - col[2]
                    rr = r + col[3]
                    d2 = dx * dx + dz * dz
                    if d2 >= rr * rr:
                        continue
                    if d2 > 1e-9:
                        d = math.sqrt(d2)
                        hit = (dx / d, dz / d, rr - d)
                    else:
                        hit = (1.0, 0.0, rr)
                if hit:
                    nx, nz, pen = hit
                    self.x += nx * pen
                    self.z += nz * pen
                    cx += nx * pen
                    cz += nz * pen
                    self._hit(self._bounce(nx, nz, off), "wall", cx, cz, nx, nz, r)
            for ai in (traffic if ry <= 3.0 else ()):
                if abs(ai.x - cx) > 6.5 or abs(ai.z - cz) > 6.5:
                    continue
                crush = crusher and not isinstance(ai, PlayerCar)         # a monster truck rolls right over them
                for (ox, oz) in ai.circles():
                    dx, dz = cx - ox, cz - oz
                    rr = (0.6 * r + 0.95) if crush else r + 0.95
                    d2 = dx * dx + dz * dz
                    if crush and d2 < rr * rr:
                        try:
                            vh = VEHICLES[ai.mi]["hr"]
                        except (IndexError, KeyError, AttributeError):
                            vh = 1.6
                        sq = getattr(ai, "squash", 0.0)
                        self.climb_t = max(self.climb_t, min(2.6, vh * (1.0 - 0.7 * sq) * 0.85))
                        self._cr_t = clamp((dx * math.cos(self.h) - dz * math.sin(self.h)) * 6.0, -12.0, 12.0)
                        ai.squash = min(1.0, sq + 0.05)
                        ai.speed = 0.0
                        ai.cruise = 0.0
                        self.vx *= 0.995
                        self.vz *= 0.995
                        if not getattr(ai, "crushed", False):
                            ai.crushed = True
                            self.crushed.append(ai)
                        continue
                    if crush:
                        continue
                    rr = r + 0.95
                    d2 = dx * dx + dz * dz
                    if 1e-9 < d2 < rr * rr:
                        d = math.sqrt(d2)
                        nx, nz, pen = dx / d, dz / d, rr - d
                        self.x += nx * pen * 0.7
                        self.z += nz * pen * 0.7
                        ai.x -= nx * pen * 0.3
                        ai.z -= nz * pen * 0.3
                        ai.speed *= 0.9
                        cx += nx * pen * 0.7
                        cz += nz * pen * 0.7
                        self._hit(self._bounce(nx, nz, off, 0.35), "car", cx, cz, nx, nz, r)
            if bounds:
                hit = None
                if cx < lo:
                    hit = (1.0, 0.0, lo - cx)
                elif cx > hi:
                    hit = (-1.0, 0.0, cx - hi)
                elif cz < lo:
                    hit = (0.0, 1.0, lo - cz)
                elif cz > hi:
                    hit = (0.0, -1.0, cz - hi)
                if hit:
                    self.x += hit[0] * hit[2]
                    self.z += hit[1] * hit[2]
                    self._hit(self._bounce(hit[0], hit[1], off), "wall", cx, cz, hit[0], hit[1], r)


# =============================================================================
#  CITY TRAFFIC  (cars follow the road grid and turn randomly at junctions)
# =============================================================================
class TrafficCar:
    def __init__(self, world, rnd):
        self.world = world
        self.rnd = rnd
        self.mi = rnd.randrange(len(CAR_MODELS))
        self.color = rnd.choice(COLORS)[1]
        self.lane = rnd.choice(LANE_OFFSETS)
        self.cruise = rnd.uniform(10.0, 17.0)
        self.speed = self.cruise * 0.5
        self.pending = None
        self.stuck = 0.0
        self.ghost = 0.0
        self.spin = 0.0
        self.steer_vis = 0.0
        self.braking = False
        self.x = self.z = self.h = 0.0
        self.d = (0, 1)
        self.ti = self.tj = 0
        self.passed = False

    def place(self, px, pz, dmin, dmax, avoid):
        w, rnd, g = self.world, self.rnd, self.world.grid
        i0 = int(clamp(round((px - w.origin) / PITCH), 0, g))
        j0 = int(clamp(round((pz - w.origin) / PITCH), 0, g))
        off = self.lane * TRAFFIC_SIDE
        cand = None
        for attempt in range(140):
            span = 6 if attempt < 90 else g
            i = int(clamp(i0 + rnd.randint(-span, span), 0, g))
            j = int(clamp(j0 + rnd.randint(-span, span), 0, g))
            dirs = [d for d in DIRS if 0 <= i + d[0] <= g and 0 <= j + d[1] <= g]
            d = rnd.choice(dirs)
            t = rnd.uniform(14.0, PITCH - 14.0)
            x = w.node(i) + d[0] * t + (-d[1]) * off
            z = w.node(j) + d[1] * t + d[0] * off
            cand = (x, z, d, i + d[0], j + d[1])
            if attempt < 120 and not (dmin <= math.hypot(x - px, z - pz) <= dmax):
                continue
            if any(math.hypot(x - ax, z - az) < 12.0 for ax, az in avoid):
                continue
            break
        self.x, self.z, self.d, self.ti, self.tj = cand
        self.h = math.atan2(self.d[0], self.d[1])
        self.pending = None
        self.speed = self.cruise * 0.5
        self.ghost = 0.0
        self.passed = False

    def circles(self):
        fx, fz = math.sin(self.h), math.cos(self.h)
        return ((self.x + fx * 1.1, self.z + fz * 1.1), (self.x - fx * 1.1, self.z - fz * 1.1))

    def pick_dir(self):
        g = self.world.grid
        dx, dz = self.d
        opts = [d for d in DIRS if d != (-dx, -dz) and 0 <= self.ti + d[0] <= g and 0 <= self.tj + d[1] <= g]
        if not opts:
            return (-dx, -dz)
        if (dx, dz) in opts and self.rnd.random() < 0.55:
            return (dx, dz)
        return self.rnd.choice(opts)

    def update(self, dt, others):
        w = self.world
        dx, dz = self.d
        rx, rz = -dz, dx
        off = self.lane * TRAFFIC_SIDE
        qx, qz = w.node(self.ti) + rx * off, w.node(self.tj) + rz * off
        s = (self.x - qx) * dx + (self.z - qz) * dz
        if self.pending is None and s > -14.0:
            self.pending = self.pick_dir()
        turning = False
        if self.pending is not None:
            pdx, pdz = self.pending
            dot_r = rx * pdx + rz * pdz
            trig = -2.5 if dot_r > 0.5 else (1.0 if dot_r < -0.5 else -1.0)
            turning = (pdx, pdz) != (dx, dz)
            if s > trig:
                self.ti += pdx
                self.tj += pdz
                self.d = (pdx, pdz)
                self.pending = None
                dx, dz = self.d
                rx, rz = -dz, dx
                qx, qz = w.node(self.ti) + rx * off, w.node(self.tj) + rz * off
        t = (self.x - qx) * dx + (self.z - qz) * dz
        look = 6.0 + self.speed * 0.25
        tx, tz = qx + dx * (t + look), qz + dz * (t + look)
        err = wrap_angle(math.atan2(tx - self.x, tz - self.z) - self.h)
        self.h += clamp(err * 3.0, -2.0, 2.0) * dt * clamp(self.speed / 2.5, 0.0, 1.0)
        self.steer_vis = -clamp(err * 0.6, -0.5, 0.5)
        fx, fz = math.sin(self.h), math.cos(self.h)
        target = self.cruise
        if turning or abs(err) > 0.5:
            target = min(target, 7.0)
        if self.ghost <= 0:
            for ox, oz in others:
                rxv, rzv = ox - self.x, oz - self.z
                if abs(rxv) + abs(rzv) < 0.01:
                    continue
                ahead = rxv * fx + rzv * fz
                if 0.0 < ahead < 9.0 + self.speed * 0.7 and abs(-rxv * fz + rzv * fx) < 2.3:
                    target = 0.0 if ahead < 6.5 else min(target, 4.0)
                    break
        if self.speed > target:
            self.speed = max(target, self.speed - 16.0 * dt)
        else:
            self.speed = min(target, self.speed + 4.5 * dt)
        if self.speed < 0.3 and target == 0.0:
            self.stuck += dt
            if self.stuck > 4.0:
                self.ghost, self.stuck = 3.0, 0.0
        else:
            self.stuck = 0.0
        if self.ghost > 0:
            self.ghost -= dt
        self.braking = self.speed > target + 0.5
        self.x += fx * self.speed * dt
        self.z += fz * self.speed * dt
        self.spin += math.degrees(self.speed * dt / CAR_MODELS[self.mi]["wr"])


class CityTraffic:
    def __init__(self, world, count, rnd, px, pz, dmin=45.0, dmax=420.0):
        self.world = world
        self.cars = []
        avoid = [(px, pz)]
        for _ in range(count):
            c = TrafficCar(world, rnd)
            c.place(px, pz, dmin, dmax, avoid)
            avoid.append((c.x, c.z))
            self.cars.append(c)

    def update(self, dt, player):
        pos = [(c.x, c.z) for c in self.cars] + [(player.x, player.z)]
        for c in self.cars:
            c.update(dt, pos)
            if (c.x - player.x) ** 2 + (c.z - player.z) ** 2 > 480.0 ** 2:
                c.place(player.x, player.z, 260.0, 420.0, pos)


# =============================================================================
#  HIGHWAY TRAFFIC
# =============================================================================
class HighwayCar:
    def __init__(self, rnd):
        self.rnd = rnd
        self.mi = rnd.randrange(len(CAR_MODELS))
        self.color = rnd.choice(COLORS)[1]
        self.spin = 0.0
        self.steer_vis = 0.0
        self.braking = False
        self.change_t = rnd.uniform(3.0, 9.0)
        self.reset(0, 0.0, False)

    def reset(self, lane, z, oncoming):
        rnd = self.rnd
        self.oncoming = oncoming
        self.lane = lane
        self.x = self.tx = (HW_ONC if oncoming else HW_FWD)[lane]
        self.z = z
        lo, hi = (25.0, 38.0) if oncoming else {0: (20, 26), 1: (24, 30), 2: (28, 36), 3: (32, 42)}[lane]
        self.cruise = rnd.uniform(lo, hi)
        self.speed = self.cruise
        self.h = math.pi if oncoming else 0.0
        self.scored = False
        self.last_dz = None

    def circles(self):
        return ((self.x, self.z + 1.3), (self.x, self.z - 1.3))

    def update(self, dt, cars):
        dirn = -1.0 if self.oncoming else 1.0
        target = self.cruise
        for o in cars:                                    # keep a gap to the car in front (same direction)
            if o is not self and o.oncoming == self.oncoming and abs(o.x - self.x) < 2.2 \
                    and 0.0 < (o.z - self.z) * dirn < 26.0:
                target = min(target, o.speed)
                self.braking = True
        if self.speed > target:
            self.speed = max(target, self.speed - 14.0 * dt)
        else:
            self.speed = min(target, self.speed + 3.0 * dt)
            self.braking = False
        lat = 0.0
        if abs(self.tx - self.x) > 0.05:
            lat = clamp(self.tx - self.x, -1.0, 1.0) * 2.4
            self.x += lat * dt
        else:
            self.x = self.tx
        self.h = math.atan2(lat, dirn * max(self.speed, 1.0))
        self.steer_vis = -clamp(lat * 0.15, -0.4, 0.4) * dirn
        self.z += dirn * self.speed * dt
        self.spin += math.degrees(dirn * self.speed * dt / CAR_MODELS[self.mi]["wr"])


class HighwayTraffic:
    def __init__(self, rnd, player, density=1.0, oncoming=True, changes=False):
        self.rnd = rnd
        self.changes = changes
        self.oncoming = oncoming
        self.cars = []
        n_fwd = int(22 * density)
        n_onc = int(10 * density) if oncoming else 0
        for k in range(n_fwd + n_onc):
            c = HighwayCar(rnd)
            self._spawn(c, k >= n_fwd, player.z - 40.0, player.z + 520.0, player)
            self.cars.append(c)

    def _spawn(self, c, oncoming, z0, z1, player):
        rnd = self.rnd
        lane, z = 0, z1
        for _ in range(60):
            lane = rnd.randrange(2 if oncoming else 4)
            z = rnd.uniform(z0, z1)
            x = (HW_ONC if oncoming else HW_FWD)[lane]
            if abs(x - player.x) < 4.5 and abs(z - player.z) < 40.0:
                continue
            if any(o is not c and o.oncoming == oncoming and (abs(o.x - x) < 2.0 or abs(o.tx - x) < 2.0)
                   and abs(o.z - z) < 40.0 for o in self.cars):
                continue
            break
        else:
            z += 250.0 if (oncoming or z0 > player.z) else -40.0     # no free spot: put it further away
        c.reset(lane, z, oncoming)

    def update(self, dt, player):
        rnd = self.rnd
        pz = player.z
        for c in self.cars:
            c.update(dt, self.cars)
            if c.oncoming:
                if c.z < pz - 150.0:
                    self._spawn(c, True, pz + 320.0, pz + 700.0, player)
            else:
                if c.z < pz - 140.0:
                    self._spawn(c, False, pz + 300.0, pz + 560.0, player)
                elif c.z > pz + 900.0:
                    self._spawn(c, False, pz - 125.0, pz - 105.0, player)
                elif self.changes:
                    c.change_t -= dt
                    if c.change_t <= 0 and abs(c.tx - c.x) < 0.05:
                        c.change_t = rnd.uniform(3.0, 8.0)
                        nl = c.lane + rnd.choice((-1, 1))
                        if 0 <= nl < 4:
                            nx = HW_FWD[nl]
                            clear = True
                            for o in self.cars:
                                if o is c or o.oncoming or not (abs(o.x - nx) < 2.0 or abs(o.tx - nx) < 2.0):
                                    continue
                                dz = o.z - c.z
                                if -(28.0 + 3.0 * max(0.0, o.speed - c.speed)) < dz < 28.0 + 3.0 * max(0.0, c.speed - o.speed):
                                    clear = False
                                    break
                            if clear and not (abs(player.x - nx) < 2.5 and abs(player.z - c.z) < 30.0):
                                c.lane, c.tx = nl, nx


# =============================================================================
#  DRAG RACE RIVAL
# =============================================================================
class DragOpponent:
    def __init__(self, mi, color, accel, vmax, reaction, shift_delay, lane_x):
        self.mi, self.color = mi, color
        self.accel, self.vmax = accel, vmax
        self.reaction, self.shift_delay = reaction, shift_delay
        self.x, self.z, self.h = lane_x, DRAG_START, 0.0
        self.v = 0.0
        self.gear = 1
        self.shift_t = 0.0
        self.spin = 0.0
        self.steer_vis = 0.0
        self.braking = False
        self.speed = 0.0
        self.finish = None
        self.go_t = 0.0

    def circles(self):
        return ((self.x, self.z + 1.3), (self.x, self.z - 1.3))

    def update(self, dt, since_green):
        if since_green is None or since_green < self.reaction:
            return
        self.go_t = since_green
        n = 6
        if self.z >= DRAG_LEN and self.finish is None:
            self.finish = since_green
        if self.finish is not None:
            self.v = max(0.0, self.v - 12.0 * dt)
        elif self.shift_t > 0:
            self.shift_t -= dt
        else:
            rn = clamp(self.v / (self.vmax * gear_frac(n, self.gear)), 0.0, 1.0)
            pf = 0.6 + 0.4 * math.sin(clamp(rn, 0.0, 0.75) / 0.75 * math.pi / 2)
            self.v += self.accel * pf * max(0.0, 1.0 - (self.v / self.vmax) ** 2) * dt
            if self.gear < n and self.v > self.vmax * gear_frac(n, self.gear) * 0.95:
                self.gear += 1
                self.shift_t = self.shift_delay
        self.speed = self.v
        self.z += self.v * dt
        self.spin += math.degrees(self.v * dt / CAR_MODELS[self.mi]["wr"])


# =============================================================================
#  GAME MODES
# =============================================================================
def fmt_time(t):
    t = max(0.0, t)
    return "%d:%05.2f" % (int(t // 60), t - 60 * int(t // 60))


_QUAD = None


def shared_quadric():
    global _QUAD
    if _QUAD is None:
        _QUAD = gluNewQuadric()
    return _QUAD


def coin_list():
    if "coin" not in LISTS:
        q = shared_quadric()
        lst = glGenLists(1)
        glNewList(lst, GL_COMPILE)
        glPushMatrix()
        glRotatef(90, 0, 1, 0)
        glColor3f(1.0, 0.78, 0.10)
        glTranslatef(0, 0, -0.06)
        gluCylinder(q, 0.7, 0.7, 0.12, 14, 1)
        gluDisk(q, 0.0, 0.7, 14, 1)
        glTranslatef(0, 0, 0.12)
        gluDisk(q, 0.0, 0.7, 14, 1)
        glColor3f(1.0, 0.95, 0.55)
        glTranslatef(0, 0, 0.005)
        gluDisk(q, 0.0, 0.42, 12, 1)
        glTranslatef(0, 0, -0.13)
        gluDisk(q, 0.0, 0.42, 12, 1)
        glPopMatrix()
        glEndList()
        LISTS["coin"] = lst
    return LISTS["coin"]


def draw_checkpoint(x, z, t, col, size=1.0):
    q = shared_quadric()
    glDisable(GL_LIGHTING)
    glEnable(GL_BLEND)
    glBlendFunc(GL_SRC_ALPHA, GL_ONE)
    glDepthMask(GL_FALSE)
    glPushMatrix()
    glTranslatef(x, 0.06, z)
    glRotatef(-90, 1, 0, 0)
    glColor4f(col[0], col[1], col[2], (0.14 + 0.05 * math.sin(t * 4.0)) * size)
    gluCylinder(q, 4.4 * size, 4.4 * size, 45.0, 20, 1)
    glColor4f(col[0], col[1], col[2], 0.60 * size)
    gluDisk(q, 3.5 * size, 4.5 * size, 24, 1)
    glPopMatrix()
    glPushMatrix()
    glTranslatef(x, 2.6 + 0.4 * math.sin(t * 3.0), z)
    glRotatef(t * 90.0, 0, 1, 0)
    glColor4f(col[0], col[1], col[2], 0.9)
    for k in range(8):
        glPushMatrix()
        glRotatef(k * 45.0, 0, 1, 0)
        glTranslatef(4.4 * size, 0, 0)
        draw_box(-0.25, -0.25, -0.25, 0.25, 0.25, 0.25)
        glPopMatrix()
    glPopMatrix()
    glDepthMask(GL_TRUE)
    glDisable(GL_BLEND)
    glEnable(GL_LIGHTING)


def random_road_point(world, rnd):
    g = world.grid
    if rnd.random() < 0.5:
        return world.node(rnd.randint(0, g)) + rnd.uniform(-7, 7), world.node(rnd.randint(0, g - 1)) + rnd.uniform(0, PITCH)
    return world.node(rnd.randint(0, g - 1)) + rnd.uniform(0, PITCH), world.node(rnd.randint(0, g)) + rnd.uniform(-7, 7)


class CoinField:
    def __init__(self, world, n, rnd, cx=0.0, cz=0.0, radius=None):
        self.coins = []
        tries = 0
        while len(self.coins) < n and tries < n * 60:
            tries += 1
            x, z = random_road_point(world, rnd)
            if radius is not None and math.hypot(x - cx, z - cz) > radius:
                continue
            if math.hypot(x - cx, z - cz) < 25.0:
                continue
            self.coins.append([x, z, True, rnd.uniform(0, 6.3)])

    def collect(self, px, pz):
        got = []
        for c in self.coins:
            if c[2] and abs(c[0] - px) < 3.3 and abs(c[1] - pz) < 3.3:
                c[2] = False
                got.append((c[0], c[1]))
        return got

    def left(self):
        return sum(1 for c in self.coins if c[2])

    def draw(self, eye, t):
        lst = coin_list()
        for c in self.coins:
            if not c[2] or abs(c[0] - eye[0]) > 150 or abs(c[1] - eye[2]) > 150:
                continue
            glPushMatrix()
            glTranslatef(c[0], 1.4 + 0.2 * math.sin(t * 3.0 + c[3]), c[1])
            glRotatef(t * 140.0 + c[3] * 57.0, 0, 1, 0)
            glCallList(lst)
            glPopMatrix()


class Mode:
    key = "free"
    world_key = "city"
    has_countdown = True
    title = ""

    def __init__(self, g, level=None):
        self.g = g
        self.level = level
        self.phase = "count" if self.has_countdown else "run"
        self.count = 3.99
        self.last_n = 4
        self.popups = []
        self.result = None
        self.end_t = 0.0
        self.t = 0.0
        self.flash = 0.0
        self.flash_col = (1.0, 1.0, 1.0)
        self.traffic = None
        self.cars_hit = None             # list of cars the player can collide with (None = traffic.cars)

    @property
    def enabled(self):
        return self.phase != "count"

    def draw_cars(self):
        return self.traffic.cars if self.traffic else []

    def hit_cars(self):
        if self.cars_hit is not None:
            return self.cars_hit
        return self.traffic.cars if self.traffic else []

    def setup(self):
        pass

    def on_go(self):
        pass

    def run(self, dt):
        pass

    def draw3d(self, eye):
        pass

    def hud(self, w, h):
        pass

    def marks(self):
        return []

    def popup(self, text, col=(255, 255, 255), size=44):
        self.popups.append(dict(t=text, life=1.7, max=1.7, c=col, s=size))
        if len(self.popups) > 4:
            self.popups.pop(0)

    def do_flash(self, col, amount=0.5):
        self.flash, self.flash_col = amount, col

    def update(self, dt):
        self.t += dt
        self.flash = max(0.0, self.flash - dt * 1.8)
        for p in self.popups:
            p["life"] -= dt
        self.popups = [p for p in self.popups if p["life"] > 0]
        g = self.g
        if self.phase == "count":
            self.count -= dt
            n = int(math.ceil(self.count))
            if n != self.last_n:
                self.last_n = n
                if n > 0:
                    g.audio.play("beep")
            if self.count <= 0:
                self.phase = "run"
                g.audio.play("go")
                self.popup("GO!", (120, 255, 120), 80)
                self.on_go()
        elif self.phase == "run":
            self.run(dt)
        elif self.phase == "end":
            self.end_t -= dt
            if self.end_t <= 0:
                self.phase = "over"
                g.show_result(self.result)

    def finish(self, win, title, lines, stars=0, extra=None):
        if self.phase in ("end", "over"):
            return
        self.result = dict(win=win, title=title, lines=lines, stars=stars, mode=self.key, level=self.level,
                           extra=extra or {})
        self.phase = "end"
        self.end_t = 1.7
        self.g.player.autobrake = True

    def hud_center_time(self, w, secs, label, low=10.0):
        t = self.g.text
        col = (255, 90, 80) if secs < low else (255, 255, 255)
        t.draw(fmt_time(secs), w / 2, 14, 74, col, "c")
        t.draw(label, w / 2, 78, 28, (255, 215, 90), "c")


# --------------------------------------------------------------------- free roam
class FreeDriveMode(Mode):
    key = "open"
    world_key = "open"
    has_countdown = False
    title = "OPEN WORLD"

    def setup(self):
        g = self.g
        p = g.player
        rnd = random.Random()
        self.traffic = CityTraffic(g.world, 32, rnd, p.x, p.z)
        self.coins = CoinField(g.world, 160, random.Random(SEED), p.x, p.z, None)
        self.got = 0
        self.dist = 0.0
        self.top = 0.0

    def run(self, dt):
        g, p = self.g, self.g.player
        self.dist += math.hypot(p.vx, p.vz) * dt
        self.top = max(self.top, abs(p.vf) * 3.6)
        for (cx, cz) in self.coins.collect(p.x, p.z):
            self.got += 1
            g.audio.play("coin")
            g.particles.burst(cx, 1.4, cz, (1.0, 0.8, 0.2), 14, 5.0)
            g.save["coins"] = g.save.get("coins", 0) + 1
        g.world.stream(p.x, p.z, 1)

    def draw3d(self, eye):
        self.coins.draw(eye, self.t)

    def marks(self):
        p = self.g.player
        return [(c[0], c[1], (1.0, 0.85, 0.2)) for c in self.coins.coins if c[2] and abs(c[0] - p.x) < 170 and abs(c[1] - p.z) < 170]

    def hud(self, w, h):
        t = self.g.text
        t.draw("OPEN WORLD", w / 2, 16, 40, (255, 255, 255), "c")
        t.draw("Coins %d     Distance %.1f km     Top speed %d km/h" % (self.got, self.dist / 1000.0, self.top),
               w / 2, 58, 26, (255, 220, 120), "c")



# --------------------------------------------------------------------- sky rings (fly a plane through glowing rings)
def draw_ring(x, y, z, heading, radius, t, col, size=1.0):
    q = shared_quadric()
    glDisable(GL_LIGHTING)
    glPushMatrix()
    glTranslatef(x, y, z)
    glRotatef(math.degrees(heading), 0, 1, 0)
    glColor4f(col[0], col[1], col[2], 1.0)
    n = 22
    seg = 2.0 * math.pi * radius / n * 0.62
    for k in range(n):
        a = k * 2.0 * math.pi / n + t * 0.4
        glPushMatrix()
        glTranslatef(math.cos(a) * radius, math.sin(a) * radius, 0.0)
        glRotatef(math.degrees(a), 0, 0, 1)
        draw_box(-0.55, -seg / 2.0, -0.55, 0.55, seg / 2.0, 0.55)
        glPopMatrix()
    glEnable(GL_BLEND)
    glBlendFunc(GL_SRC_ALPHA, GL_ONE)
    glDepthMask(GL_FALSE)
    glColor4f(col[0], col[1], col[2], 0.13 * size + 0.04 * math.sin(t * 5.0))
    gluDisk(q, 0.0, radius, 28, 1)
    glColor4f(col[0], col[1], col[2], 0.25 * size)
    gluDisk(q, radius * 0.9, radius * 1.12, 28, 1)
    glDepthMask(GL_TRUE)
    glDisable(GL_BLEND)
    glPopMatrix()
    glEnable(GL_LIGHTING)


class RingsMode(Mode):
    key = "rings"
    world_key = "open"
    has_countdown = False
    title = "SKY RINGS"
    needs_plane = True
    RADIUS = 18.0

    def setup(self):
        g, p = self.g, self.g.player
        self.traffic = None
        m = p.model
        p.y = 80.0
        p.vy = 0.0
        p.sp = m["vlift"] * 1.5
        p.thr_set = p.thr = 0.75
        p.pit = 2.0
        p.vf = p.sp
        self.rings = []
        self.px, self.pz, self.py, self.ph = p.x, p.z, 80.0, p.h
        for _ in range(4):
            self.add_ring()
        self.bank = 45.0
        self.passed = 0
        self.missed = 0
        self.combo = 0
        self.score = 0
        self.side = None
        self.pen_cd = 0.0
        self.top = 0.0

    def add_ring(self):
        w, rnd = self.g.world, self.g.rnd
        lim = w.max - 120.0
        for _ in range(12):
            h = self.ph + rnd.uniform(-0.25, 0.25)
            d = rnd.uniform(150.0, 200.0)
            x, z = self.px + math.sin(h) * d, self.pz + math.cos(h) * d
            if abs(x) < lim and abs(z) < lim:
                break
        else:                                              # near the edge: turn back to the middle
            h = math.atan2(-self.px, -self.pz) + rnd.uniform(-0.3, 0.3)
            d = 170.0
            x, z = self.px + math.sin(h) * d, self.pz + math.cos(h) * d
        y = clamp(self.py + rnd.uniform(-30.0, 30.0), 55.0, 150.0)
        self.rings.append([x, y, z, h])
        self.px, self.pz, self.py, self.ph = x, z, y, h

    def run(self, dt):
        g, p = self.g, self.g.player
        self.bank -= dt
        self.pen_cd = max(0.0, self.pen_cd - dt)
        self.top = max(self.top, p.sp * 3.6)
        rx, ry, rz, rh = self.rings[0]
        ax, az = math.sin(rh), math.cos(rh)
        dx, dy, dz = p.x - rx, p.y + 1.5 - ry, p.z - rz
        s_now = dx * ax + dz * az
        if self.side is not None and self.side < 0.0 <= s_now:
            lat = math.hypot(dx - ax * s_now, dz - az * s_now)
            off = math.hypot(lat, dy)
            if off <= self.RADIUS * 1.05:
                self.passed += 1
                self.combo += 1
                pts = 100 + 25 * min(self.combo - 1, 8) + int(max(0.0, 1.0 - off / self.RADIUS) * 50)
                self.score += pts
                add = 8.0 if self.combo < 5 else 9.0
                self.bank += add
                g.stat("rings", 1)
                g.audio.play("ding")
                g.particles.burst(rx, ry, rz, (1.0, 0.85, 0.2), 28, 12.0)
                self.do_flash((1.0, 0.9, 0.4), 0.25)
                self.popup("RING  +%d s" % add if self.combo < 2 else "RING x%d  +%d s" % (self.combo, add), (255, 225, 120), 44)
            else:
                self.missed += 1
                self.combo = 0
                self.bank -= 2.0
                g.audio.play("fail", 0.4)
                self.popup("MISSED  -2 s", (255, 110, 90), 40)
            self.rings.pop(0)
            self.add_ring()
            self.side = None
        else:
            self.side = s_now
            if s_now > 0.0 and math.hypot(dx, dz) > 240.0:     # flew past / beside it and left it far behind
                self.missed += 1
                self.combo = 0
                self.bank -= 2.0
                self.popup("MISSED  -2 s", (255, 110, 90), 40)
                self.rings.pop(0)
                self.add_ring()
                self.side = None
        if p.impact > 9.0 and self.pen_cd <= 0:
            self.pen_cd = 1.5
            self.bank -= 4.0
            self.combo = 0
            self.popup("CRASH  -4 s", (255, 110, 90), 40)
        if self.bank <= 0:
            self.bank = 0.0
            reward = min(160, 12 * self.passed)
            self.finish(True, "TIME UP", ["Rings  %d" % self.passed, "Score  %d" % self.score,
                                         "Top speed  %d km/h" % int(self.top)],
                        extra=dict(score=self.score, best_key="rings_best", reward=reward))

    def draw3d(self, eye):
        for i, (x, y, z, h) in enumerate(self.rings[:3]):
            if i == 0:
                draw_ring(x, y, z, h, self.RADIUS, self.t, (1.0, 0.85, 0.15))
            else:
                draw_ring(x, y, z, h, self.RADIUS, self.t, (0.45, 0.8, 1.0), 0.6 / i)

    def marks(self):
        return [(r[0], r[2], (1.0, 0.9, 0.1) if i == 0 else (0.5, 0.8, 1.0)) for i, r in enumerate(self.rings[:3])]

    def hud(self, w, h):
        g, p, t = self.g, self.g.player, self.g.text
        self.hud_center_time(w, self.bank, "RINGS %d      SCORE %d      COMBO x%d" % (self.passed, self.score, self.combo), 10.0)
        rx, ry, rz, _ = self.rings[0]
        ang = wrap_angle(math.atan2(rx - p.x, rz - p.z) - p.h)
        glPushMatrix()
        glTranslatef(w / 2, 150, 0)
        glRotatef(-math.degrees(ang), 0, 0, 1)
        glColor4f(1.0, 0.85, 0.15, 0.95)
        glBegin(GL_TRIANGLES)
        glVertex2f(0, -30); glVertex2f(-20, 18); glVertex2f(0, 8)
        glVertex2f(0, -30); glVertex2f(20, 18); glVertex2f(0, 8)
        glEnd()
        glPopMatrix()
        dh = ry - (p.y + 1.5)
        t.draw("%d m   %s %d m" % (math.hypot(rx - p.x, rz - p.z), "CLIMB" if dh > 0 else "DESCEND", abs(dh)),
               w / 2, 186, 28, (255, 255, 255), "c")
        if self.t < 6.0:
            t.draw("W / S: throttle    A / D: bank    DOWN arrow: nose up    UP arrow: nose down    SHIFT: boost",
                   w / 2, h - 90, 24, (255, 255, 255), "c", alpha=clamp(6.0 - self.t, 0, 1))



# --------------------------------------------------------------------- checkpoint challenge (city mode + story races)
class CheckpointMode(Mode):
    key = "city"
    world_key = "city"
    title = "CITY MODE"

    def __init__(self, g, level=None, params=None):
        Mode.__init__(self, g, level)
        self.story = params is not None
        P = params or {}
        self.n = P.get("cps", 0)
        self.vref = P.get("vref", 15.0)
        self.tcount = P.get("traffic", 22)
        self.pen = P.get("penalty", 3.0)

    def pick(self, fx, fz):
        w, rnd = self.g.world, self.g.rnd
        best = None
        for _ in range(80):
            i, j = rnd.randint(1, w.grid - 1), rnd.randint(1, w.grid - 1)
            x, z = w.node(i), w.node(j)
            d = math.hypot(x - fx, z - fz)
            best = (x, z)
            if 170.0 <= d <= 430.0:
                return x, z
        return best

    def leg_time(self, a, b):
        return math.hypot(a[0] - b[0], a[1] - b[1]) / self.vref + 3.0

    def setup(self):
        g, p = self.g, self.g.player
        self.traffic = CityTraffic(g.world, self.tcount, g.rnd, p.x, p.z)
        self.cp = self.pick(p.x, p.z)
        self.nxt = self.pick(*self.cp)
        self.budget = self.leg_time((p.x, p.z), self.cp) + 8.0
        self.bank = self.budget
        self.reached = 0
        self.score = 0
        self.pen_cd = 0.0

    def run(self, dt):
        g, p = self.g, self.g.player
        self.bank -= dt
        self.pen_cd = max(0.0, self.pen_cd - dt)
        if math.hypot(p.x - self.cp[0], p.z - self.cp[1]) < 8.5:
            self.reached += 1
            self.score += 100
            g.audio.play("ding")
            g.particles.burst(self.cp[0], 2.0, self.cp[1], (0.3, 0.9, 1.0), 30, 9.0)
            self.do_flash((0.4, 0.9, 1.0), 0.35)
            if self.story and self.reached >= self.n:
                frac = self.bank / max(1.0, self.budget)
                stars = 3 if frac >= 0.30 else 2 if frac >= 0.12 else 1
                self.finish(True, "LEVEL COMPLETE", ["Checkpoints  %d / %d" % (self.reached, self.n),
                                                     "Time left  %.1f s" % self.bank], stars)
                return
            add = self.leg_time(self.cp, self.nxt)
            self.bank += add
            self.budget += add
            self.popup("CHECKPOINT  +%d s" % add, (120, 230, 255))
            self.cp, self.nxt = self.nxt, self.pick(*self.nxt)
        if p.impact > 9.0 and self.pen_cd <= 0 and p.last_hit == "car":
            self.pen_cd = 1.5
            self.bank -= self.pen
            self.popup("CRASH  -%d s" % self.pen, (255, 110, 90), 40)
        if self.bank <= 0:
            self.bank = 0.0
            if self.story:
                self.finish(False, "TIME UP", ["Checkpoints  %d / %d" % (self.reached, self.n)])
            else:
                total = self.score + int(p.nitro * 0)
                self.finish(True, "TIME UP", ["Checkpoints  %d" % self.reached, "Score  %d" % total],
                            extra=dict(score=total, best_key="city_best"))

    def draw3d(self, eye):
        draw_checkpoint(self.cp[0], self.cp[1], self.t, (1.0, 0.85, 0.15))
        draw_checkpoint(self.nxt[0], self.nxt[1], self.t, (0.6, 0.7, 0.8), 0.6)

    def marks(self):
        return [(self.cp[0], self.cp[1], (1.0, 0.9, 0.1)), (self.nxt[0], self.nxt[1], (0.6, 0.7, 0.8))]

    def hud(self, w, h):
        g, p, t = self.g, self.g.player, self.g.text
        if self.phase == "count":
            return
        label = ("CHECKPOINT %d / %d" % (self.reached + 1, self.n)) if self.story else \
                ("CHECKPOINTS %d      SCORE %d" % (self.reached, self.score))
        self.hud_center_time(w, self.bank, label)
        ang = wrap_angle(math.atan2(self.cp[0] - p.x, self.cp[1] - p.z) - p.h)
        glPushMatrix()
        glTranslatef(w / 2, 150, 0)
        glRotatef(-math.degrees(ang), 0, 0, 1)
        glColor4f(1.0, 0.85, 0.15, 0.95)
        glBegin(GL_TRIANGLES)
        glVertex2f(0, -30); glVertex2f(-20, 18); glVertex2f(0, 8)
        glVertex2f(0, -30); glVertex2f(20, 18); glVertex2f(0, 8)
        glEnd()
        glPopMatrix()
        t.draw("%d m" % math.hypot(self.cp[0] - p.x, self.cp[1] - p.z), w / 2, 186, 28, (255, 255, 255), "c")


# --------------------------------------------------------------------- police chase
class PoliceCar(TrafficCar):
    """A pursuit car: drives straight at the player, feels its way round buildings."""

    def __init__(self, world, rnd):
        TrafficCar.__init__(self, world, rnd)
        self.mi = 2
        self.color = (0.93, 0.93, 0.97)
        self.speed = 8.0
        self.vtop = 30.0
        self.hp = 3
        self.hit_cd = 0.0
        self.stuck_t = 0.0
        self.siren = rnd.random() * 6.0

    def chase(self, dt, player, boost):
        w = self.world
        self.hit_cd = max(0.0, self.hit_cd - dt)
        tx, tz = player.x + player.vx * 0.5, player.z + player.vz * 0.5
        dist = math.hypot(tx - self.x, tz - self.z)
        err = wrap_angle(math.atan2(tx - self.x, tz - self.z) - self.h)

        def blocked(a, d):
            return any(self._hits_wall(self.x + math.sin(a) * d, self.z + math.cos(a) * d, 1.7))
        near = False
        for d in (7.0, 15.0):
            if blocked(self.h, d):
                near = near or d < 10.0
                if not blocked(self.h + 0.7, 10.0):
                    err = 1.1
                elif not blocked(self.h - 0.7, 10.0):
                    err = -1.1
                else:
                    err = 1.4
                break
        target = self.vtop * (boost if dist > 160.0 else 1.0)
        if near:
            target = min(target, 6.0)
        if abs(err) > 0.9:
            target = min(target, 12.0)
        self.h += clamp(err * 2.6, -1.9, 1.9) * dt * clamp(self.speed / 3.0, 0.2, 1.0)
        if self.speed < target:
            self.speed = min(target, self.speed + 13.0 * dt)
        else:
            self.speed = max(target, self.speed - 26.0 * dt)
        fx, fz = math.sin(self.h), math.cos(self.h)
        self.x += fx * self.speed * dt
        self.z += fz * self.speed * dt
        for col in w.query(self.x, self.z, 2.0):
            if col[0] == "b":
                hit = circle_vs_aabb(self.x, self.z, 1.6, col[1], col[2], col[3], col[4])
            else:
                dx, dz = self.x - col[1], self.z - col[2]
                rr = 1.6 + col[3]
                d2 = dx * dx + dz * dz
                hit = None
                if 1e-9 < d2 < rr * rr:
                    d = math.sqrt(d2)
                    hit = (dx / d, dz / d, rr - d)
            if hit:
                self.x += hit[0] * hit[2]
                self.z += hit[1] * hit[2]
                self.speed *= 0.6
        self.steer_vis = -clamp(err * 0.5, -0.5, 0.5)
        self.braking = self.speed > target + 2.0
        self.spin += math.degrees(self.speed * dt / CAR_MODELS[self.mi]["wr"])
        if self.speed < 2.5:
            self.stuck_t += dt
        else:
            self.stuck_t = 0.0
        return dist

    def _hits_wall(self, x, z, r):
        for col in self.world.query(x, z, r):
            if col[0] == "b":
                if circle_vs_aabb(x, z, r, col[1], col[2], col[3], col[4]):
                    yield True
            else:
                if (x - col[1]) ** 2 + (z - col[2]) ** 2 < (r + col[3]) ** 2:
                    yield True


class PoliceMode(Mode):
    key = "police"
    world_key = "open"
    has_countdown = True
    title = "POLICE CHASE"
    DURATION = 100.0

    def setup(self):
        g, p = self.g, self.g.player
        self.traffic = CityTraffic(g.world, 14, g.rnd, p.x, p.z)
        self.lvl = SETTINGS["police"]
        self.cops = []
        self.bank = self.DURATION
        self.busted = 0.0
        self.takedowns = 0
        self.spawn_t = 0.0
        self.max_cops = 4 + self.lvl
        for _ in range(2):
            self.add_cop()
        self.cars_hit = self.traffic.cars + self.cops

    def add_cop(self, far=False):
        g, p = self.g, self.g.player
        c = PoliceCar(g.world, g.rnd)
        c.vtop = POLICE_SPEED[self.lvl] + g.rnd.uniform(-2.0, 2.0)
        avoid = [(k.x, k.z) for k in self.cops] + [(p.x, p.z)]
        c.place(p.x, p.z, 130.0 if not far else 200.0, 230.0 if not far else 320.0, avoid)
        c.speed = 8.0
        c.vtop_base = c.vtop
        self.cops.append(c)
        return c

    def run(self, dt):
        g, p = self.g, self.g.player
        self.bank -= dt
        self.spawn_t += dt
        if self.spawn_t > 18.0 - 3.0 * self.lvl and len(self.cops) < self.max_cops:
            self.spawn_t = 0.0
            self.add_cop()
            self.popup("BACKUP INBOUND", (120, 170, 255), 36)
        close = 99999.0
        for c in list(self.cops):
            d = c.chase(dt, p, 1.28)
            close = min(close, d)
            c.hit_cd = c.hit_cd
            if d > 420.0 or c.stuck_t > 2.2:
                c.place(p.x, p.z, 160.0, 260.0, [(k.x, k.z) for k in self.cops] + [(p.x, p.z)])
                c.speed = 8.0
                c.stuck_t = 0.0
            elif d < 4.2 and p.impact > 8.0 and c.hit_cd <= 0.0 and p.last_hit == "car":
                c.hit_cd = 1.0
                c.hp -= 1
                g.audio.play("ding", 0.4)
                if c.hp <= 0:
                    self.cops.remove(c)
                    self.takedowns += 1
                    g.stat("takedowns", 1)
                    g.particles.burst(c.x, 1.0, c.z, (1.0, 0.5, 0.1), 40, 12.0)
                    self.popup("TAKEDOWN!", (255, 200, 80), 50)
                    self.spawn_t = max(self.spawn_t, 10.0 - 3.0 * self.lvl)
        self.cars_hit = self.traffic.cars + self.cops
        speed = math.hypot(p.vx, p.vz)
        if close < 11.0 and speed < 13.0:
            self.busted += dt * 0.5
        else:
            self.busted = max(0.0, self.busted - dt * 0.4)
        score = self.takedowns * 150 + int((self.DURATION - self.bank) * 5)
        if self.busted >= 1.0:
            self.finish(False, "BUSTED", ["Survived  %d s" % int(self.DURATION - self.bank),
                                          "Takedowns  %d" % self.takedowns, "Score  %d" % score],
                        extra=dict(score=score, best_key="police_best"))
        elif p.damage >= 1.0:
            self.finish(False, "WRECKED", ["Survived  %d s" % int(self.DURATION - self.bank),
                                           "Takedowns  %d" % self.takedowns, "Score  %d" % score],
                        extra=dict(score=score, best_key="police_best"))
        elif self.bank <= 0.0:
            self.bank = 0.0
            score += 300
            reward = 60 + 30 * self.lvl + 25 * self.takedowns
            g.stat("escapes", 1)
            self.finish(True, "YOU ESCAPED!", ["Takedowns  %d" % self.takedowns, "Difficulty  %s" % POLICE_NAMES[self.lvl],
                                              "Score  %d" % score],
                        extra=dict(score=score, best_key="police_best", reward=reward))

    def draw_cars(self):
        return self.traffic.cars + self.cops

    def draw3d(self, eye):
        glDisable(GL_LIGHTING)
        for c in self.cops:
            if abs(c.x - eye[0]) > 220 or abs(c.z - eye[2]) > 220:
                continue
            ph = math.sin((self.t + c.siren) * 12.0)
            glPushMatrix()
            glTranslatef(c.x, 1.75, c.z)
            glRotatef(math.degrees(c.h), 0, 1, 0)
            glColor3f(1.0, 0.12, 0.12) if ph > 0 else glColor3f(0.25, 0.05, 0.05)
            draw_box(-0.75, 0.0, -0.15, -0.05, 0.16, 0.15)
            glColor3f(0.12, 0.3, 1.0) if ph <= 0 else glColor3f(0.04, 0.07, 0.25)
            draw_box(0.05, 0.0, -0.15, 0.75, 0.16, 0.15)
            glEnable(GL_BLEND)
            glBlendFunc(GL_SRC_ALPHA, GL_ONE)
            glDepthMask(GL_FALSE)
            glColor4f(1.0, 0.1, 0.1, 0.35) if ph > 0 else glColor4f(0.1, 0.3, 1.0, 0.35)
            draw_box(-1.5 if ph > 0 else 0.0, -0.1, -0.6, 0.0 if ph > 0 else 1.5, 0.5, 0.6)
            glDepthMask(GL_TRUE)
            glDisable(GL_BLEND)
            glPopMatrix()
        glEnable(GL_LIGHTING)

    def marks(self):
        return [(c.x, c.z, (1.0, 0.2, 0.2)) for c in self.cops]

    def hud(self, w, h):
        t = self.g.text
        if self.phase == "count":
            t.draw("Escape the police!  Keep moving - don't let them box you in.", w / 2, h - 90, 26, (255, 255, 255), "c")
            return
        self.hud_center_time(w, self.bank, "SURVIVE      COPS %d      TAKEDOWNS %d" % (len(self.cops), self.takedowns), 10.0)
        rect2d(w / 2 - 150, 112, 300, 14, (0, 0, 0, 0.55))
        rect2d(w / 2 - 150, 112, 300 * clamp(self.busted, 0, 1), 14, (1.0, 0.3 + 0.2 * (1 - self.busted), 0.2, 0.95))
        t.draw("BUSTED", w / 2, 128, 18, (255, 255, 255), "c")
        p = self.g.player
        if self.cops:
            n = min(self.cops, key=lambda c: (c.x - p.x) ** 2 + (c.z - p.z) ** 2)
            ang = wrap_angle(math.atan2(n.x - p.x, n.z - p.z) - p.h)
            glPushMatrix()
            glTranslatef(w / 2, 200, 0)
            glRotatef(-math.degrees(ang), 0, 0, 1)
            glColor4f(1.0, 0.25, 0.25, 0.85)
            glBegin(GL_TRIANGLES)
            glVertex2f(0, -20); glVertex2f(-13, 12); glVertex2f(13, 12)
            glEnd()
            glPopMatrix()


# --------------------------------------------------------------------- delivery missions
class DeliveryMode(CheckpointMode):
    key = "delivery"
    world_key = "open"
    has_countdown = False
    title = "DELIVERY"

    def __init__(self, g, level=None, params=None):
        CheckpointMode.__init__(self, g, level, None)
        self.vref = 17.0

    def setup(self):
        g, p = self.g, self.g.player
        self.traffic = CityTraffic(g.world, 20, g.rnd, p.x, p.z)
        self.stage = "pickup"
        self.cp = self.pick(p.x, p.z)
        self.dest = None
        self.bank = self.leg_time((p.x, p.z), self.cp) + 12.0
        self.cargo = 100.0
        self.done = 0
        self.earned = 0
        self.leg_budget = 1.0
        self.pen_cd = 0.0

    def run(self, dt):
        g, p = self.g, self.g.player
        self.bank -= dt
        self.pen_cd = max(0.0, self.pen_cd - dt)
        if self.stage == "deliver" and p.impact > 5.0 and self.pen_cd <= 0.0:
            self.pen_cd = 0.6
            self.cargo = max(0.0, self.cargo - (p.impact - 3.0) * 1.8)
            self.popup("CARGO %d%%" % int(self.cargo), (255, 150, 90), 34)
        tgt = self.cp if self.stage == "pickup" else self.dest
        if math.hypot(p.x - tgt[0], p.z - tgt[1]) < 9.0 and math.hypot(p.vx, p.vz) < 40.0:
            g.audio.play("ding")
            g.particles.burst(tgt[0], 2.0, tgt[1], (0.4, 1.0, 0.5), 30, 9.0)
            self.do_flash((0.5, 1.0, 0.6), 0.3)
            if self.stage == "pickup":
                self.stage = "deliver"
                self.dest = self.pick(*self.cp)
                self.cargo = 100.0
                add = self.leg_time(self.cp, self.dest) + 6.0
                self.bank += add
                self.leg_budget = add
                self.popup("PACKAGE LOADED  +%d s" % add, (120, 255, 150))
            else:
                dist = math.hypot(self.dest[0] - self.cp[0], self.dest[1] - self.cp[1])
                if self.cargo <= 0.0:
                    pay = 0
                    self.popup("CARGO DESTROYED", (255, 90, 70), 46)
                else:
                    pay = int((30 + dist / 9.0) * (self.cargo / 100.0) * (1.3 if self.bank > 0.4 * self.leg_budget else 1.0))
                    self.popup("DELIVERED  +%d coins" % pay, (255, 220, 90), 46)
                self.done += 1
                self.earned += pay
                g.save["coins"] = g.save.get("coins", 0) + pay
                g.stat("earned", pay)
                g.stat("deliveries", 1)
                self.cp = self.pick(*self.dest)
                self.stage = "pickup"
                add = self.leg_time(self.dest, self.cp) + 8.0
                self.bank += add
        if self.bank <= 0.0:
            self.bank = 0.0
            self.finish(True, "SHIFT OVER", ["Deliveries  %d" % self.done, "Coins earned  %d" % self.earned],
                        extra=dict(score=self.earned, best_key="delivery_best", reward=0))

    def draw3d(self, eye):
        tgt = self.cp if self.stage == "pickup" else self.dest
        draw_checkpoint(tgt[0], tgt[1], self.t, (0.3, 1.0, 0.4) if self.stage == "pickup" else (1.0, 0.45, 0.2))

    def marks(self):
        tgt = self.cp if self.stage == "pickup" else self.dest
        return [(tgt[0], tgt[1], (0.3, 1.0, 0.4) if self.stage == "pickup" else (1.0, 0.45, 0.2))]

    def hud(self, w, h):
        p, t = self.g.player, self.g.text
        tgt = self.cp if self.stage == "pickup" else self.dest
        label = "DELIVERIES %d      EARNED %d" % (self.done, self.earned)
        self.hud_center_time(w, self.bank, label)
        ang = wrap_angle(math.atan2(tgt[0] - p.x, tgt[1] - p.z) - p.h)
        col = (0.3, 1.0, 0.4) if self.stage == "pickup" else (1.0, 0.5, 0.2)
        glPushMatrix()
        glTranslatef(w / 2, 150, 0)
        glRotatef(-math.degrees(ang), 0, 0, 1)
        glColor4f(col[0], col[1], col[2], 0.95)
        glBegin(GL_TRIANGLES)
        glVertex2f(0, -30); glVertex2f(-20, 18); glVertex2f(0, 8)
        glVertex2f(0, -30); glVertex2f(20, 18); glVertex2f(0, 8)
        glEnd()
        glPopMatrix()
        t.draw("%s   %d m" % ("PICK UP" if self.stage == "pickup" else "DELIVER", math.hypot(tgt[0] - p.x, tgt[1] - p.z)),
               w / 2, 186, 28, (int(col[0] * 255), int(col[1] * 255), int(col[2] * 255)), "c")
        if self.stage == "deliver":
            c = self.cargo / 100.0
            rect2d(w / 2 - 110, 222, 220, 10, (0, 0, 0, 0.55))
            rect2d(w / 2 - 110, 222, 220 * c, 10, (1.0 - c, 0.4 + 0.6 * c, 0.2, 0.95))
            t.draw("CARGO %d%%  -  drive gently!" % int(self.cargo), w / 2, 234, 18, (255, 255, 255), "c")



# --------------------------------------------------------------------- local multiplayer modes (2-3 players, split screen)
def _ordinal(n):
    return ("1st", "2nd", "3rd")[n] if n < 3 else "%dth" % (n + 1)


class MPMode(Mode):
    mp = True
    collide_players = True
    show_players = True

    def __init__(self, g, level=None):
        Mode.__init__(self, g, level)
        self.n = g.nplayers
        self.traffics = [None] * self.n
        self.order = []                      # player indices in the order they were knocked out
        self.out_t = [0.0] * self.n

    def tr(self, i):
        return self.traffics[i].cars if self.traffics[i] else []

    def draw_cars(self):
        return self.tr(self.g.pi)

    def hit_cars(self):
        lst = list(self.tr(self.g.pi))
        if self.collide_players:
            lst += [q for j, q in enumerate(self.g.pool[:self.n]) if j != self.g.pi]
        return lst

    def update_traffic(self, dt, i, p):
        if self.traffics[i]:
            self.traffics[i].update(dt, p)

    def mpopup(self, i, text, col=(255, 255, 255), size=40):
        self.popups.append(dict(t=text, life=1.7, max=1.7, c=col, s=size, pl=i))
        if len(self.popups) > 8:
            self.popups.pop(0)

    def alive(self):
        return [i for i in range(self.n) if not self.g.pool[i].out]

    def knock_out(self, i, reason):
        p = self.g.pool[i]
        if p.out:
            return
        p.out = True
        p.out_reason = reason
        p.autobrake = True
        self.order.append(i)
        self.out_t[i] = self.t
        if "CRASH" in reason or "WREC" in reason:
            p.damage = 1.0
        self.g.audio.play("fail", 0.6)

    def finish(self, win, title, lines, stars=0, extra=None):
        ex = dict(extra or {})
        ex["reward"] = 0
        Mode.finish(self, win, title, lines, stars, ex)
        for q in self.g.pool[:self.n]:
            q.autobrake = True

    def ranking_lines(self, scores, fmt):
        order = sorted(range(self.n), key=lambda i: -scores[i])
        return ["%s   Player %d   %s" % (_ordinal(k), i + 1, fmt(i)) for k, i in enumerate(order)], order

    def board(self):
        return []

    def hud_arrow(self, w, tgt, col, y=150):
        g, p = self.g, self.g.player
        ang = wrap_angle(math.atan2(tgt[0] - p.x, tgt[1] - p.z) - p.h)
        glPushMatrix()
        glTranslatef(w / 2, y, 0)
        glRotatef(-math.degrees(ang), 0, 0, 1)
        glColor4f(col[0], col[1], col[2], 0.95)
        glBegin(GL_TRIANGLES)
        glVertex2f(0, -26); glVertex2f(-17, 15); glVertex2f(0, 6)
        glVertex2f(0, -26); glVertex2f(17, 15); glVertex2f(0, 6)
        glEnd()
        glPopMatrix()


class MPTrafficMode(MPMode):
    key = "traffic"
    world_key = "highway"
    title = "TRAFFIC RACING"
    collide_players = False
    show_players = False

    def setup(self):
        g, n = self.g, self.n
        self.score = [0.0] * n
        self.combo = [0] * n
        self.combo_t = [0.0] * n
        self.near = [0] * n
        self.dist = [0.0] * n
        self.top = [0.0] * n
        self.start_z = [0.0] * n
        for i in range(n):
            p = g.pool[i]
            self.traffics[i] = HighwayTraffic(g.rnd, p, 1.0, True, False)
            self.start_z[i] = p.z

    def run(self, dt):
        g = self.g
        for i in range(self.n):
            p = g.pool[i]
            if p.out:
                continue
            kmh = abs(p.vf) * 3.6
            self.dist[i] = p.z - self.start_z[i]
            self.top[i] = max(self.top[i], kmh)
            if kmh > 60:
                self.score[i] += dt * kmh * 0.12 * (1 + 0.1 * self.combo[i])
            self.combo_t[i] -= dt
            if self.combo_t[i] <= 0:
                self.combo[i] = 0
            for c in self.traffics[i].cars:
                dz = c.z - p.z
                if c.last_dz is not None and not c.scored and c.last_dz * dz <= 0 and abs(dz) < 40:
                    c.scored = True
                    lateral = abs(c.x - p.x)
                    side = -clamp((c.x - p.x) / 4.0, -1.0, 1.0)
                    if lateral < (5.0 if c.oncoming else 4.2) and kmh > 60 and p.last_hit is None and p.y < 2.5:
                        close = lateral < 3.2
                        pts = int(50 * (1 + self.combo[i]) * (2 if c.oncoming else 1) * (2 if close else 1))
                        self.combo[i] += 1
                        self.combo_t[i] = 3.5
                        self.near[i] += 1
                        self.score[i] += pts
                        self.mpopup(i, ("CLOSE CALL  +%d" if close else "NEAR MISS  +%d") % pts,
                                    (255, 120, 80) if close else (255, 235, 90), 36)
                        g.audio.play("whoosh", 0.7, side)
                c.last_dz = dz
            if p.impact > 6.0 and p.last_hit == "car":
                g.do_crash_fx(p)
                self.knock_out(i, "CRASHED!")
        if not self.alive():
            lines, order = self.ranking_lines(self.score, lambda i: "%d pts   %.2f km" % (self.score[i], self.dist[i] / 1000.0))
            self.finish(True, "PLAYER %d WINS!" % (order[0] + 1), lines)

    def board(self):
        return [(i, "%d" % self.score[i], self.g.pool[i].out) for i in range(self.n)]

    def hud(self, w, h):
        g, t, i = self.g, self.g.text, self.g.pi
        if self.phase == "count":
            return
        t.draw("%d" % self.score[i], w / 2, 8, 70, (255, 255, 255), "c")
        t.draw("%.2f km    NEAR MISSES %d" % (self.dist[i] / 1000.0, self.near[i]), w / 2, 76, 24, (255, 215, 90), "c")
        if self.combo[i] > 0 and not g.player.out:
            sz = 44 + 5 * min(self.combo[i], 8)
            t.draw("COMBO x%d" % (self.combo[i] + 1), w / 2, 112, sz, (255, 200, 60), "c")


class MPCityMode(MPMode):
    key = "city"
    world_key = "open"
    title = "CITY RACE"
    pick = CheckpointMode.pick
    leg_time = CheckpointMode.leg_time

    def setup(self):
        g, n = self.g, self.n
        self.vref = 15.0
        self.score = [0] * n
        self.got = [0] * n
        for i in range(n):
            p = g.pool[i]
            self.traffics[i] = CityTraffic(g.world, 14, g.rnd, p.x, p.z)
        p0 = g.pool[0]
        self.cp = self.pick(p0.x, p0.z)
        self.nxt = self.pick(*self.cp)
        self.bank = self.leg_time((p0.x, p0.z), self.cp) + 14.0

    def run(self, dt):
        g = self.g
        self.bank -= dt
        for i in range(self.n):
            p = g.pool[i]
            if math.hypot(p.x - self.cp[0], p.z - self.cp[1]) < 8.5:
                self.score[i] += 100
                self.got[i] += 1
                g.audio.play("ding")
                g.particles.burst(self.cp[0], 2.0, self.cp[1], (0.3, 0.9, 1.0), 30, 9.0)
                add = self.leg_time(self.cp, self.nxt)
                self.bank += add
                for j in range(self.n):
                    self.mpopup(j, ("YOU GOT IT!  +%d s" % add) if j == i else ("PLAYER %d TOOK IT" % (i + 1)),
                                (120, 230, 255) if j == i else (255, 200, 120), 36)
                self.cp, self.nxt = self.nxt, self.pick(*self.nxt)
                break
        if self.bank <= 0:
            self.bank = 0.0
            lines, order = self.ranking_lines(self.score, lambda i: "%d checkpoints" % self.got[i])
            self.finish(True, "PLAYER %d WINS!" % (order[0] + 1), lines)

    def draw3d(self, eye):
        draw_checkpoint(self.cp[0], self.cp[1], self.t, (1.0, 0.85, 0.15))
        draw_checkpoint(self.nxt[0], self.nxt[1], self.t, (0.6, 0.7, 0.8), 0.6)

    def marks(self):
        return [(self.cp[0], self.cp[1], (1.0, 0.9, 0.1)), (self.nxt[0], self.nxt[1], (0.6, 0.7, 0.8))]

    def board(self):
        return [(i, "%d" % self.score[i], False) for i in range(self.n)]

    def hud(self, w, h):
        t, i = self.g.text, self.g.pi
        if self.phase == "count":
            t.draw("First to each checkpoint scores!", w / 2, h * 0.5, 30, (255, 255, 255), "c")
            return
        self.hud_center_time(w, self.bank, "YOUR SCORE %d" % self.score[i], 10.0)
        self.hud_arrow(w, self.cp, (1.0, 0.85, 0.15))


class MPOpenMode(MPMode):
    key = "open"
    world_key = "open"
    has_countdown = False
    title = "OPEN WORLD"

    def setup(self):
        g = self.g
        for i in range(self.n):
            p = g.pool[i]
            self.traffics[i] = CityTraffic(g.world, 16, g.rnd, p.x, p.z)

    def hud(self, w, h):
        self.g.text.draw("FREE ROAM  -  P to pause", w / 2, 12, 26, (255, 255, 255), "c")


class MPPoliceMode(MPMode):
    key = "police"
    world_key = "open"
    title = "POLICE CHASE"
    DURATION = 100.0

    def setup(self):
        g, n = self.g, self.n
        self.lvl = SETTINGS["police"]
        self.cops = []
        self.bank = self.DURATION
        self.busted = [0.0] * n
        self.takedowns = [0] * n
        self.spawn_t = 0.0
        self.max_cops = 4 + self.lvl + 2 * (n - 1)
        for i in range(n):
            p = g.pool[i]
            self.traffics[i] = CityTraffic(g.world, 10, g.rnd, p.x, p.z)
        for _ in range(2 * n):
            self.add_cop()

    def add_cop(self):
        g = self.g
        al = self.alive() or [0]
        tgt = g.pool[g.rnd.choice(al)]
        c = PoliceCar(g.world, g.rnd)
        c.vtop = POLICE_SPEED[self.lvl] + g.rnd.uniform(-2.0, 2.0)
        avoid = [(k.x, k.z) for k in self.cops] + [(q.x, q.z) for q in g.pool[:self.n]]
        c.place(tgt.x, tgt.z, 130.0, 230.0, avoid)
        c.speed = 8.0
        self.cops.append(c)

    def draw_cars(self):
        return self.tr(self.g.pi) + self.cops

    def hit_cars(self):
        return MPMode.hit_cars(self) + self.cops

    def score_of(self, i):
        surv = (self.out_t[i] if self.g.pool[i].out else self.t)
        return int(self.takedowns[i] * 150 + surv * 5)

    def run(self, dt):
        g = self.g
        self.bank -= dt
        self.spawn_t += dt
        al = self.alive()
        if self.spawn_t > 18.0 - 3.0 * self.lvl and len(self.cops) < self.max_cops:
            self.spawn_t = 0.0
            self.add_cop()
        if al:
            for c in list(self.cops):
                tgt = min((g.pool[i] for i in al), key=lambda q: (q.x - c.x) ** 2 + (q.z - c.z) ** 2)
                d = c.chase(dt, tgt, 1.28)
                if d > 420.0 or c.stuck_t > 2.2:
                    victim = g.pool[g.rnd.choice(al)]
                    c.place(victim.x, victim.z, 160.0, 260.0, [(k.x, k.z) for k in self.cops])
                    c.speed = 8.0
                    c.stuck_t = 0.0
        for i in al:
            p = g.pool[i]
            close = 99999.0
            for c in list(self.cops):
                d = math.hypot(c.x - p.x, c.z - p.z)
                close = min(close, d)
                if d < 4.2 and p.impact > 8.0 and c.hit_cd <= 0.0 and p.last_hit == "car":
                    c.hit_cd = 1.0
                    c.hp -= 1
                    g.audio.play("ding", 0.4)
                    if c.hp <= 0:
                        self.cops.remove(c)
                        self.takedowns[i] += 1
                        g.particles.burst(c.x, 1.0, c.z, (1.0, 0.5, 0.1), 40, 12.0)
                        self.mpopup(i, "TAKEDOWN!", (255, 200, 80), 46)
            if close < 11.0 and math.hypot(p.vx, p.vz) < 13.0:
                self.busted[i] += dt * 0.5
            else:
                self.busted[i] = max(0.0, self.busted[i] - dt * 0.4)
            if self.busted[i] >= 1.0:
                self.knock_out(i, "BUSTED!")
            elif p.damage >= 1.0:
                self.knock_out(i, "WRECKED!")
        sc = [self.score_of(i) + (300 if not g.pool[i].out else 0) for i in range(self.n)]
        if not self.alive():
            lines, order = self.ranking_lines(sc, lambda i: "%d pts   %s" % (sc[i], "caught" if g.pool[i].out else "escaped"))
            self.finish(False, "EVERYONE BUSTED", lines)
        elif self.bank <= 0.0:
            self.bank = 0.0
            lines, order = self.ranking_lines(sc, lambda i: "%d pts   %s" % (sc[i], "caught" if g.pool[i].out else "ESCAPED"))
            self.finish(True, "ESCAPED!", lines)

    draw3d = PoliceMode.draw3d

    def marks(self):
        return [(c.x, c.z, (1.0, 0.2, 0.2)) for c in self.cops]

    def board(self):
        return [(i, "%d" % (self.score_of(i)), self.g.pool[i].out) for i in range(self.n)]

    def hud(self, w, h):
        t, i, g = self.g.text, self.g.pi, self.g
        if self.phase == "count":
            t.draw("Escape the police!  Keep moving.", w / 2, h * 0.5, 30, (255, 255, 255), "c")
            return
        self.hud_center_time(w, self.bank, "SURVIVE     COPS %d     TAKEDOWNS %d" % (len(self.cops), self.takedowns[i]), 10.0)
        rect2d(w / 2 - 130, 108, 260, 12, (0, 0, 0, 0.55))
        rect2d(w / 2 - 130, 108, 260 * clamp(self.busted[i], 0, 1), 12, (1.0, 0.3, 0.2, 0.95))
        t.draw("BUSTED", w / 2, 122, 16, (255, 255, 255), "c")
        p = g.player
        if self.cops and not p.out:
            n_ = min(self.cops, key=lambda c: (c.x - p.x) ** 2 + (c.z - p.z) ** 2)
            self.hud_arrow(w, (n_.x, n_.z), (1.0, 0.25, 0.25), 190)


# --------------------------------------------------------------------- coin rush (story)
class MPDragMode(MPMode):
    """Drag race for 2-4 players, side by side. Everybody revs, the lights go green, first across the line wins."""
    key = "drag"
    world_key = "drag"
    title = "DRAG RACE"
    collide_players = False

    @property
    def enabled(self):
        return True                       # you may rev the engine while staged

    def setup(self):
        g, n = self.g, self.n
        sp = 8.0 if n == 2 else 5.6
        for i in range(n):
            q = g.pool[i]
            q.place(((i - (n - 1) / 2.0) * sp, DRAG_START, 0.0))
            q.hold = True
            q.manual = False
        self.t_green = None
        self.fin = [None] * n
        self.trap = [0.0] * n
        self.first_t = None

    def on_go(self):
        for q in self.g.pool[:self.n]:
            q.release_hold()
        self.t_green = 0.0

    def run(self, dt):
        g, n = self.g, self.n
        self.t_green += dt
        for i in range(n):
            q = g.pool[i]
            if self.fin[i] is None and q.z >= DRAG_LEN:
                self.fin[i] = self.t_green
                self.trap[i] = abs(q.vf) * 3.6
                q.autobrake = True
                if self.first_t is None:
                    self.first_t = self.t_green
                    g.audio.play("ding")
                self.mpopup(i, "FINISH  %.3f s" % self.fin[i], (255, 225, 120), 44)
        if all(f is not None for f in self.fin) or (self.first_t is not None and self.t_green - self.first_t > 12.0):
            order = sorted(range(n), key=lambda i: (0, self.fin[i]) if self.fin[i] is not None else (1, -g.pool[i].z))
            lines = []
            for k, i in enumerate(order):
                if self.fin[i] is not None:
                    lines.append("%s   Player %d   %.3f s   %d km/h" % (_ordinal(k), i + 1, self.fin[i], self.trap[i]))
                else:
                    lines.append("%s   Player %d   DNF  (%d m)" % (_ordinal(k), i + 1, max(0, g.pool[i].z)))
            self.finish(True, "PLAYER %d WINS!" % (order[0] + 1), lines)

    def board(self):
        return [(i, ("%.2f s" % self.fin[i]) if self.fin[i] is not None else "%d m" % max(0, self.g.pool[i].z), False)
                for i in range(self.n)]

    def draw3d(self, eye):
        if self.phase == "count":
            draw_drag_tree(int(clamp(4 - math.ceil(self.count), 0, 3)), False)
        else:
            draw_drag_tree(3, True)

    def hud(self, w, h):
        g, t, i = self.g, self.g.text, self.g.pi
        p = g.player
        if self.t_green is None:
            t.draw("Hold throttle to rev. Release at the GREEN LIGHT, needle in the green zone!", w / 2, 40, 20, (255, 215, 90), "c")
        else:
            et = self.fin[i] if self.fin[i] is not None else self.t_green
            t.draw("%.2f s" % et, w / 2, 24, 64, (255, 255, 255), "c")
        bw = min(420.0, w * 0.7)
        bx, by = w / 2 - bw / 2, 96 if self.t_green is None else 100
        rect2d(bx, by, bw, 20, (0, 0, 0, 0.55))
        rect2d(bx + bw * 0.60, by, bw * 0.24, 20, (0.2, 0.8, 0.3, 0.55))
        rect2d(bx + bw * 0.84, by, bw * 0.16, 20, (0.9, 0.2, 0.15, 0.55))
        rect2d(bx + bw * clamp(p.rn, 0, 1) - 3, by - 5, 6, 30, (1, 1, 1, 1))
        ty = h - 60
        tw = min(560.0, w * 0.8)
        rect2d(w / 2 - tw / 2, ty, tw, 10, (0, 0, 0, 0.55))
        for j in range(self.n):
            f = clamp((g.pool[j].z - DRAG_START) / (DRAG_LEN - DRAG_START), 0, 1)
            c = MP_COLS[j]
            big = 1.0 if j == i else 0.7
            rect2d(w / 2 - tw / 2 + tw * f - 6 * big, ty - 5 * big, 12 * big, 20 * big, (c[0], c[1], c[2], 1))


class MPRingsMode(MPMode):
    """Sky rings for 2-4 planes: everybody flies the same rings, the first through each ring scores a bonus."""
    key = "rings"
    world_key = "open"
    has_countdown = False
    title = "SKY RINGS"
    needs_plane = True
    plane_keys = True
    collide_players = False
    RADIUS = 18.0
    add_ring = RingsMode.add_ring

    def setup(self):
        g, n = self.g, self.n
        bx, bz, bh = g.world.spawn_pose(self)
        for i in range(n):
            q = g.pool[i]
            lat = 45.0 * (i - (n - 1) / 2.0)
            q.place((bx + math.cos(bh) * lat, bz - math.sin(bh) * lat, bh))
            m = q.model
            q.y, q.vy = 80.0, 0.0
            q.sp = m["vlift"] * 1.5
            q.thr_set = q.thr = 0.75
            q.pit = 2.0
            q.vf = q.sp
        self.rings = []
        self.px, self.pz, self.py, self.ph = bx, bz, 80.0, bh
        for _ in range(6):
            self.add_ring()
        self.idx, self.side = [0] * n, [None] * n
        self.score, self.passed, self.combo, self.pen = [0] * n, [0] * n, [0] * n, [0.0] * n
        self.claimed = set()
        self.bank = 90.0

    def run(self, dt):
        g, n = self.g, self.n
        self.bank -= dt
        for i in range(n):
            q = g.pool[i]
            self.pen[i] = max(0.0, self.pen[i] - dt)
            while len(self.rings) < self.idx[i] + 5:
                self.add_ring()
            rx, ry, rz, rh = self.rings[self.idx[i]]
            ax, az = math.sin(rh), math.cos(rh)
            dx, dy, dz = q.x - rx, q.y + 1.5 - ry, q.z - rz
            s_now = dx * ax + dz * az
            if self.side[i] is not None and self.side[i] < 0.0 <= s_now:
                lat = math.hypot(dx - ax * s_now, dz - az * s_now)
                off = math.hypot(lat, dy)
                if off <= self.RADIUS * 1.05:
                    self.passed[i] += 1
                    self.combo[i] += 1
                    pts = 100 + 25 * min(self.combo[i] - 1, 8) + int(max(0.0, 1.0 - off / self.RADIUS) * 50)
                    first = self.idx[i] not in self.claimed
                    if first:
                        self.claimed.add(self.idx[i])
                        pts += 50
                    self.score[i] += pts
                    g.audio.play("ding", 0.6)
                    g.particles.burst(rx, ry, rz, (1.0, 0.85, 0.2), 24, 12.0)
                    self.mpopup(i, "RING  +%d%s" % (pts, "  FIRST!" if first else ""), (255, 225, 120), 40)
                else:
                    self.combo[i] = 0
                    self.mpopup(i, "MISSED", (255, 110, 90), 38)
                self.idx[i] += 1
                self.side[i] = None
            else:
                self.side[i] = s_now
                if s_now > 0.0 and math.hypot(dx, dz) > 240.0:
                    self.combo[i] = 0
                    self.idx[i] += 1
                    self.side[i] = None
                    self.mpopup(i, "MISSED", (255, 110, 90), 38)
            if q.impact > 9.0 and self.pen[i] <= 0.0:
                self.pen[i] = 1.5
                self.score[i] = max(0, self.score[i] - 50)
                self.combo[i] = 0
                self.mpopup(i, "CRASH  -50", (255, 110, 90), 38)
        if self.bank <= 0.0:
            self.bank = 0.0
            lines, order = self.ranking_lines(self.score, lambda i: "%d pts   %d rings" % (self.score[i], self.passed[i]))
            self.finish(True, "PLAYER %d WINS!" % (order[0] + 1), lines)

    def draw3d(self, eye):
        i = self.g.pi
        for k, (x, y, z, h) in enumerate(self.rings[self.idx[i]:self.idx[i] + 3]):
            if k == 0:
                draw_ring(x, y, z, h, self.RADIUS, self.t, (1.0, 0.85, 0.15))
            else:
                draw_ring(x, y, z, h, self.RADIUS, self.t, (0.45, 0.8, 1.0), 0.6 / k)

    def marks(self):
        i = self.g.pi
        return [(r[0], r[2], (1.0, 0.9, 0.1) if k == 0 else (0.5, 0.8, 1.0)) for k, r in enumerate(self.rings[self.idx[i]:self.idx[i] + 3])]

    def board(self):
        return [(i, "%d" % self.score[i], False) for i in range(self.n)]

    def hud(self, w, h):
        g, t, i = self.g, self.g.text, self.g.pi
        p = g.player
        self.hud_center_time(w, self.bank, "YOUR SCORE %d      RINGS %d" % (self.score[i], self.passed[i]), 10.0)
        rx, ry, rz, _ = self.rings[self.idx[i]]
        self.hud_arrow(w, (rx, rz), (1.0, 0.85, 0.15))
        dh = ry - (p.y + 1.5)
        t.draw("%d m   %s %d m" % (math.hypot(rx - p.x, rz - p.z), "CLIMB" if dh > 0 else "DESCEND", abs(dh)),
               w / 2, 186, 24, (255, 255, 255), "c")
        if self.t < 8.0:
            t.draw(PLANE_HELP[i], w / 2, h - 60, 20, (255, 255, 255), "c", alpha=clamp(8.0 - self.t, 0, 1))


class MPDeliveryMode(MPMode):
    """Delivery for 2-4 players: everybody has their own jobs, the most coins earned when the shift ends wins."""
    key = "delivery"
    world_key = "open"
    has_countdown = False
    title = "DELIVERY"
    pick = CheckpointMode.pick
    leg_time = CheckpointMode.leg_time

    def setup(self):
        g, n = self.g, self.n
        self.vref = 17.0
        self.stage = ["pickup"] * n
        self.cp, self.dest = [None] * n, [None] * n
        self.cargo, self.done, self.earned, self.pen = [100.0] * n, [0] * n, [0] * n, [0.0] * n
        for i in range(n):
            p = g.pool[i]
            self.traffics[i] = CityTraffic(g.world, 16, g.rnd, p.x, p.z)
            self.cp[i] = self.pick(p.x, p.z)
        self.bank = 150.0

    def target(self, i):
        return self.cp[i] if self.stage[i] == "pickup" else self.dest[i]

    def run(self, dt):
        g, n = self.g, self.n
        self.bank -= dt
        for i in range(n):
            p = g.pool[i]
            self.pen[i] = max(0.0, self.pen[i] - dt)
            if self.stage[i] == "deliver" and p.impact > 5.0 and self.pen[i] <= 0.0:
                self.pen[i] = 0.6
                self.cargo[i] = max(0.0, self.cargo[i] - (p.impact - 3.0) * 1.8)
                self.mpopup(i, "CARGO %d%%" % int(self.cargo[i]), (255, 150, 90), 32)
            tgt = self.target(i)
            if math.hypot(p.x - tgt[0], p.z - tgt[1]) < 9.0 and math.hypot(p.vx, p.vz) < 40.0:
                g.audio.play("ding", 0.6)
                g.particles.burst(tgt[0], 2.0, tgt[1], (0.4, 1.0, 0.5), 24, 9.0)
                if self.stage[i] == "pickup":
                    self.stage[i] = "deliver"
                    self.dest[i] = self.pick(*self.cp[i])
                    self.cargo[i] = 100.0
                    self.mpopup(i, "PACKAGE LOADED", (120, 255, 150), 38)
                else:
                    dist = math.hypot(self.dest[i][0] - self.cp[i][0], self.dest[i][1] - self.cp[i][1])
                    pay = int((30 + dist / 9.0) * (self.cargo[i] / 100.0))
                    self.mpopup(i, ("DELIVERED  +%d" % pay) if pay else "CARGO DESTROYED", (255, 220, 90), 42)
                    self.done[i] += 1
                    self.earned[i] += pay
                    self.cp[i] = self.pick(*self.dest[i])
                    self.stage[i] = "pickup"
        if self.bank <= 0.0:
            self.bank = 0.0
            lines, order = self.ranking_lines(self.earned, lambda i: "%d coins   %d deliveries" % (self.earned[i], self.done[i]))
            self.finish(True, "PLAYER %d WINS!" % (order[0] + 1), lines)

    def draw3d(self, eye):
        i = self.g.pi
        tgt = self.target(i)
        draw_checkpoint(tgt[0], tgt[1], self.t, (0.3, 1.0, 0.4) if self.stage[i] == "pickup" else (1.0, 0.45, 0.2))

    def marks(self):
        i = self.g.pi
        tgt = self.target(i)
        return [(tgt[0], tgt[1], (0.3, 1.0, 0.4) if self.stage[i] == "pickup" else (1.0, 0.45, 0.2))]

    def board(self):
        return [(i, "%d" % self.earned[i], False) for i in range(self.n)]

    def hud(self, w, h):
        t, i, p = self.g.text, self.g.pi, self.g.player
        self.hud_center_time(w, self.bank, "EARNED %d      DELIVERIES %d" % (self.earned[i], self.done[i]))
        tgt = self.target(i)
        col = (0.3, 1.0, 0.4) if self.stage[i] == "pickup" else (1.0, 0.5, 0.2)
        self.hud_arrow(w, tgt, col)
        t.draw("%s   %d m" % ("PICK UP" if self.stage[i] == "pickup" else "DELIVER", math.hypot(tgt[0] - p.x, tgt[1] - p.z)),
               w / 2, 186, 24, (int(col[0] * 255), int(col[1] * 255), int(col[2] * 255)), "c")


class CoinRushMode(Mode):
    key = "coins"
    world_key = "city"
    title = "COIN RUSH"

    def __init__(self, g, level=None, params=None):
        Mode.__init__(self, g, level)
        P = params or {}
        self.n, self.radius, self.time = P.get("n", 12), P.get("radius", 200), P.get("time", 60)
        self.tcount = P.get("traffic", 10)

    def setup(self):
        g, p = self.g, self.g.player
        self.traffic = CityTraffic(g.world, self.tcount, g.rnd, p.x, p.z)
        self.coins = CoinField(g.world, self.n, g.rnd, p.x, p.z, self.radius)
        self.n = len(self.coins.coins)
        self.left_t = float(self.time)
        self.got = 0

    def run(self, dt):
        g, p = self.g, self.g.player
        self.left_t -= dt
        for (cx, cz) in self.coins.collect(p.x, p.z):
            self.got += 1
            g.audio.play("coin")
            g.particles.burst(cx, 1.4, cz, (1.0, 0.8, 0.2), 14, 5.0)
        if self.got >= self.n:
            frac = self.left_t / self.time
            self.finish(True, "LEVEL COMPLETE", ["Coins  %d / %d" % (self.got, self.n), "Time left  %.1f s" % self.left_t],
                        3 if frac >= 0.35 else 2 if frac >= 0.15 else 1)
        elif self.left_t <= 0:
            self.left_t = 0.0
            self.finish(False, "TIME UP", ["Coins  %d / %d" % (self.got, self.n)])

    def draw3d(self, eye):
        self.coins.draw(eye, self.t)

    def marks(self):
        return [(c[0], c[1], (1.0, 0.85, 0.2)) for c in self.coins.coins if c[2]]

    def hud(self, w, h):
        if self.phase == "count":
            return
        self.hud_center_time(w, self.left_t, "COINS  %d / %d" % (self.got, self.n))


# --------------------------------------------------------------------- drift (story)
class DriftMode(Mode):
    key = "drift"
    world_key = "city"
    title = "DRIFT KING"

    def __init__(self, g, level=None, params=None):
        Mode.__init__(self, g, level)
        P = params or {}
        self.target, self.time, self.tcount = P.get("target", 3000), P.get("time", 60), P.get("traffic", 0)

    def setup(self):
        g, p = self.g, self.g.player
        self.traffic = CityTraffic(g.world, self.tcount, g.rnd, p.x, p.z) if self.tcount else None
        self.left_t = float(self.time)
        self.score = 0.0
        self.chain = 0.0
        self.chain_t = 0.0
        self.idle_t = 0.0
        self.mult = 1

    def bank_chain(self):
        if self.chain > 50:
            pts = int(self.chain)
            self.score += pts
            self.popup("DRIFT  +%d  x%d" % (pts, self.mult), (255, 200, 80), 42)
            self.g.audio.play("coin")
        self.chain = 0.0
        self.chain_t = 0.0
        self.mult = 1

    def run(self, dt):
        g, p = self.g, self.g.player
        self.left_t -= dt
        if p.drifting and p.surf == "road":
            self.chain_t += dt
            self.idle_t = 0.0
            self.mult = 1 + min(7, int(self.chain_t / 1.3))
            self.chain += p.slip * abs(p.vf) * 0.35 * self.mult * dt
        else:
            self.idle_t += dt
            if self.idle_t > 0.7 and self.chain > 0:
                self.bank_chain()
        if p.impact > 5.0 and self.chain > 0:
            self.chain, self.chain_t, self.mult = 0.0, 0.0, 1
            self.popup("CRASH!  chain lost", (255, 110, 90), 40)
        if self.left_t <= 0:
            self.bank_chain()
            ratio = self.score / float(self.target)
            if ratio >= 1.0:
                self.finish(True, "LEVEL COMPLETE", ["Drift score  %d" % self.score, "Target  %d" % self.target],
                            3 if ratio >= 1.6 else 2 if ratio >= 1.25 else 1)
            else:
                self.finish(False, "NOT ENOUGH DRIFT", ["Drift score  %d" % self.score, "Target  %d" % self.target])

    def hud(self, w, h):
        t = self.g.text
        if self.phase == "count":
            return
        self.hud_center_time(w, self.left_t, "DRIFT SCORE  %d / %d" % (self.score, self.target))
        bar_w = 420
        rect2d(w / 2 - bar_w / 2, 118, bar_w, 12, (0, 0, 0, 0.5))
        rect2d(w / 2 - bar_w / 2, 118, bar_w * clamp(self.score / float(self.target), 0, 1), 12, (1.0, 0.75, 0.15, 1.0))
        if self.chain > 0:
            t.draw("%d   x%d" % (self.chain, self.mult), w / 2, 140, 56, (255, 215, 90), "c")


# --------------------------------------------------------------------- traffic racing (highway)
class TrafficRunMode(Mode):
    key = "traffic"
    world_key = "highway"
    title = "TRAFFIC RACING"

    def __init__(self, g, level=None, params=None):
        Mode.__init__(self, g, level)
        self.story = params is not None
        P = params or {}
        self.goal = P.get("goal", None)
        self.time = P.get("limit", None)
        self.density = P.get("density", 1.0)
        self.oncoming = P.get("oncoming", True)
        self.changes = P.get("changes", False)

    def setup(self):
        g, p = self.g, self.g.player
        self.traffic = HighwayTraffic(g.rnd, p, self.density, self.oncoming, self.changes)
        self.score = 0.0
        self.combo = 0
        self.combo_t = 0.0
        self.near = 0
        self.start_z = p.z
        self.dist = 0.0
        self.left_t = float(self.time) if self.time else None
        self.top = 0.0

    def run(self, dt):
        g, p = self.g, self.g.player
        kmh = abs(p.vf) * 3.6
        self.dist = p.z - self.start_z
        self.top = max(self.top, kmh)
        if kmh > 60:
            self.score += dt * kmh * 0.12 * (1 + 0.1 * self.combo)
        self.combo_t -= dt
        if self.combo_t <= 0:
            self.combo = 0
        for c in self.traffic.cars:
            dz = c.z - p.z
            if c.last_dz is not None and not c.scored and c.last_dz * dz <= 0 and abs(dz) < 40:
                c.scored = True
                lateral = abs(c.x - p.x)
                side = -clamp((c.x - p.x) / 4.0, -1.0, 1.0)
                if lateral < (5.0 if c.oncoming else 4.2) and kmh > 60 and p.last_hit is None and p.y < 2.5:
                    close = lateral < 3.2
                    pts = int(50 * (1 + self.combo) * (2 if c.oncoming else 1) * (2 if close else 1))
                    self.combo += 1
                    self.combo_t = 3.5
                    self.near += 1
                    self.score += pts
                    label = "CLOSE CALL" if close else "NEAR MISS"
                    self.popup("%s  +%d" % (label, pts) + ("  (ONCOMING x2)" if c.oncoming else ""),
                               (255, 120, 80) if close else (255, 235, 90), 40)
                    g.audio.play("whoosh", 1.0, side)
                elif c.oncoming and lateral < 9.0:
                    g.audio.play("whoosh", 0.4, side)
            c.last_dz = dz
        if p.impact > 6.0 and p.last_hit == "car":
            g.do_crash_fx(p)
            lines = ["Score  %d" % self.score, "Distance  %.2f km" % (self.dist / 1000.0), "Near misses  %d" % self.near]
            self.finish(False, "CRASHED!", lines, extra=dict(score=int(self.score), best_key="traffic_best"))
            return
        if self.story:
            if self.dist >= self.goal:
                frac = self.left_t / self.time
                self.finish(True, "LEVEL COMPLETE", ["Distance  %.2f km" % (self.dist / 1000.0),
                                                     "Time left  %.1f s" % self.left_t, "Near misses  %d" % self.near],
                            3 if frac >= 0.25 else 2 if frac >= 0.10 else 1)
            else:
                self.left_t -= dt
                if self.left_t <= 0:
                    self.left_t = 0.0
                    self.finish(False, "TIME UP", ["Distance  %.2f / %.2f km" % (self.dist / 1000.0, self.goal / 1000.0)])

    def hud(self, w, h):
        t = self.g.text
        if self.phase == "count":
            return
        if self.story:
            self.hud_center_time(w, self.left_t, "DISTANCE  %.2f / %.2f km" % (self.dist / 1000.0, self.goal / 1000.0))
            bar_w = 420
            rect2d(w / 2 - bar_w / 2, 118, bar_w, 12, (0, 0, 0, 0.5))
            rect2d(w / 2 - bar_w / 2, 118, bar_w * clamp(self.dist / self.goal, 0, 1), 12, (0.3, 0.9, 1.0, 1.0))
        else:
            t.draw("%d" % self.score, w / 2, 10, 78, (255, 255, 255), "c")
            t.draw("SCORE      %.2f km      NEAR MISSES %d" % (self.dist / 1000.0, self.near), w / 2, 80, 26,
                   (255, 215, 90), "c")
        if self.combo > 0:
            sz = 50 + 6 * min(self.combo, 8)
            t.draw("COMBO x%d" % (self.combo + 1), w / 2, 142, sz, (255, 200, 60), "c")
            rect2d(w / 2 - 100, 142 + sz, 200 * clamp(self.combo_t / 3.5, 0, 1), 6, (1.0, 0.8, 0.2, 1.0))


# --------------------------------------------------------------------- drag race
class DragMode(Mode):
    key = "drag"
    world_key = "drag"
    title = "DRAG RACE"

    def __init__(self, g, level=None, params=None):
        Mode.__init__(self, g, level)
        self.story = params is not None
        self.P = params

    @property
    def enabled(self):
        return True                       # you may rev the engine while staged

    def setup(self):
        g, p = self.g, self.g.player
        rnd = g.rnd
        if self.story:
            rating, rt, sd = self.P["rating"], self.P["reaction"], self.P["shift_delay"]
        else:
            s = g.drag_streak
            rating = min(1.12, 0.78 + 0.04 * s)
            rt, sd = max(0.12, 0.45 - 0.03 * s), max(0.16, 0.40 - 0.02 * s)
        self.rating = rating
        pm = p.model
        mi = rnd.randrange(len(CAR_MODELS))
        self.opp = DragOpponent(mi, rnd.choice(COLORS)[1], pm["accel"] * rating, pm["vmax"] * (0.9 + 0.1 * rating),
                                rt, sd, DRAG_LANES[1])
        self.traffic = None
        self.cars_hit = []
        p.hold = True
        p.manual = g.drag_manual
        self.t_green = None
        self.p_finish = None
        self.trap = 0.0
        self.shifts = 0

    def draw_cars(self):
        return [self.opp]

    def on_go(self):
        self.g.player.release_hold()
        self.t_green = 0.0

    def update(self, dt):
        # keep the rival rolling even during the 'end' phase
        Mode.update(self, dt)
        if self.t_green is not None and self.phase in ("run", "end"):
            if self.phase == "end":
                self.t_green += dt
            self.opp.update(dt, self.t_green)

    def run(self, dt):
        g, p = self.g, self.g.player
        self.t_green += dt
        self.g.player.manual = g.drag_manual
        if p.z >= DRAG_LEN and self.p_finish is None:
            self.p_finish = self.t_green
            self.trap = abs(p.vf) * 3.6
            opp = self.opp
            if opp.finish is not None:
                margin = self.p_finish - opp.finish
                win = False
            else:
                est = self.t_green + (DRAG_LEN - opp.z) / max(opp.v, 5.0)
                margin = est - self.p_finish
                win = True
            lines = ["Your time  %.3f s" % self.p_finish, "Trap speed  %d km/h" % self.trap,
                     ("Won by  %.3f s" % margin) if win else ("Lost by  %.3f s" % margin)]
            if self.story:
                stars = (3 if margin > 0.5 else 2 if margin > 0.2 else 1) if win else 0
            else:
                stars = 0
                g.drag_streak = g.drag_streak + 1 if win else 0
                lines.append("Win streak  %d" % g.drag_streak if win else "Streak reset")
            self.finish(win, "YOU WIN!" if win else "YOU LOSE", lines, stars,
                        extra=dict(best_et=self.p_finish if win else None))

    def draw3d(self, eye):
        if self.phase == "count":
            draw_drag_tree(int(clamp(4 - math.ceil(self.count), 0, 3)), False)
        else:
            draw_drag_tree(3, True)

    def marks(self):
        return []

    def hud(self, w, h):
        g, p, t = self.g, self.g.player, self.g.text
        mode_txt = "MANUAL GEARS  (E = shift up)" if g.drag_manual else "AUTO GEARS"
        t.draw(mode_txt + "   -   T to change", w / 2, 14, 28, (255, 255, 255), "c")
        if self.t_green is None:
            t.draw("Hold W to rev. Release at the GREEN LIGHT - keep the needle in the green zone for a perfect launch!",
                   w / 2, 52, 24, (255, 215, 90), "c")
        else:
            et = self.p_finish if self.p_finish is not None else self.t_green
            t.draw("%.2f s" % et, w / 2, 40, 80, (255, 255, 255), "c")
        # rev bar with launch zone
        bx, by, bw = w / 2 - 260, 150 if self.t_green is not None else 100, 520
        rect2d(bx, by, bw, 22, (0, 0, 0, 0.55))
        rect2d(bx + bw * 0.60, by, bw * 0.24, 22, (0.2, 0.8, 0.3, 0.55))
        rect2d(bx + bw * 0.84, by, bw * 0.16, 22, (0.9, 0.2, 0.15, 0.55))
        rect2d(bx + bw * clamp(p.rn, 0, 1) - 3, by - 5, 6, 32, (1, 1, 1, 1))
        # progress race track
        ty = h - 60
        rect2d(w / 2 - 300, ty, 600, 10, (0, 0, 0, 0.55))
        pf = clamp((p.z - DRAG_START) / (DRAG_LEN - DRAG_START), 0, 1)
        of = clamp((self.opp.z - DRAG_START) / (DRAG_LEN - DRAG_START), 0, 1)
        rect2d(w / 2 - 300 + 600 * pf - 7, ty - 5, 14, 20, (0.3, 0.9, 1.0, 1))
        rect2d(w / 2 - 300 + 600 * of - 7, ty - 5, 14, 20, (1.0, 0.4, 0.3, 1))
        t.draw("YOU", w / 2 - 300, ty + 14, 22, (120, 230, 255))
        t.draw("RIVAL", w / 2 + 300, ty + 14, 22, (255, 130, 110), "r")


# =============================================================================
#  MOUNTAIN ROAD  -  winding road through the mountains: curves, climbs, broken
#  tarmac with potholes, gravel sections, fallen rocks and mixed traffic
# =============================================================================
T_CH = 60.0                    # length of one terrain chunk (m)
T_HW = 7.0                     # half width of the road
T_COLS = (-280.0, -220.0, -170.0, -120.0, -80.0, -55.0, -40.0, -30.0, -24.0, -18.0, -11.0, -7.0, 7.0, 11.0, 18.0, 24.0, 30.0, 40.0, 55.0, 80.0, 120.0, 170.0, 220.0, 280.0)


_T_NODES = [(0.0, 0.0, 0.0), (150.0, 0.0, 0.0)]     # (z, road slope dx/dz, x of the centre line) - starts straight
_T_ZS = [0.0, 150.0]
_T_RND = random.Random(SEED * 31 + 7)


def _t_extend(zmax):
    """Add road pieces until the road is generated up to zmax:
       STRAIGHT (road straightens out), CURVE (long gentle bend), SHARP (tight turn, often a chicane)."""
    r = _T_RND
    while _T_NODES[-1][0] <= zmax:
        z, v, c = _T_NODES[-1]
        if c > 80.0:
            sgn = -1.0
        elif c < -80.0:
            sgn = 1.0
        else:
            sgn = -1.0 if v > 0 else 1.0 if v < 0 else r.choice((-1.0, 1.0))
        k = r.random()
        if k < 0.20:                                           # straight
            v2, L = (v if abs(v) < 0.5 else 0.0), r.uniform(110.0, 210.0)
        elif k < 0.50:                                         # curve
            v2, L = sgn * r.uniform(0.25, 0.65), r.uniform(140.0, 230.0)
        else:                                                  # sharp turn
            v2, L = sgn * r.uniform(1.05, 1.5), r.uniform(38.0, 55.0)
        _T_NODES.append((z + L, v2, c + L * (v + v2) * 0.5))
        _T_ZS.append(z + L)


def _t_seg(z):
    _t_extend(z + 400.0)
    i = bisect.bisect_right(_T_ZS, z) - 1
    z0, v, c = _T_NODES[i]
    z1, v2, _c = _T_NODES[i + 1]
    return z0, z1, v, v2, c


def t_dcx(z):
    """Road slope dx/dz."""
    if z <= 0.0 or _TH.get("straight"):
        return 0.0
    z0, z1, v, v2, c = _t_seg(z)
    u = (z - z0) / (z1 - z0)
    return v + (v2 - v) * u * u * (3.0 - 2.0 * u)


def t_cx(z):
    """Centre line of the road: x as a function of z."""
    if z <= 0.0 or _TH.get("straight"):
        return 0.0
    z0, z1, v, v2, c = _t_seg(z)
    u = (z - z0) / (z1 - z0)
    return c + (z1 - z0) * (v * u + (v2 - v) * (u ** 3 - 0.5 * u ** 4))


def t_s(z):
    """Stretch factor so the road keeps the same real width on diagonal stretches."""
    d = t_dcx(z)
    return math.sqrt(1.0 + d * d)


def t_x(o, z):
    return t_cx(z) + o * t_s(z)


def t_hy(z):
    """Height of the road itself (it climbs and dips)."""
    if _TH.get("straight"):
        return 0.0
    return 14.0 + 7.0 * math.sin(z / 140.0) + 3.0 * math.sin(z / 61.0 + 2.0)


SCENERY_KEYS = ("mountain", "snow", "desert", "city", "plateau", "plain", "valley", "canyon", "karst", "cirque", "foothills",
                "playa", "dunes", "mima", "butte", "mesa", "marsh", "glacier")
MODE_DESC = {"monster": "Drive a monster truck over traffic. Bigger vehicles score more.",
             "stunts": "Monster freestyle: ramps, big air, flips and crushed traffic."}
DRIVE_STYLES = ("ENDLESS DRIVE", "GATE RACE", "3 KM TIME ATTACK")
DRIVE_DESC = ("Drive as far as you can. Score for distance, overtakes and near misses.",
              "Race through the glowing gates before the clock runs out. Every gate adds time.",
              "Reach the goal 3 km down the road before time runs out. Light traffic.")
THEMES = {
    "mountain": dict(off="meadow", name="MOUNTAIN", desc="Green meadows and oak woods, rocky peaks with snow caps. Leave the road and drive anywhere.",
                     ground=(0.20, 0.38, 0.15), rock=(0.44, 0.43, 0.41), rock_from=14.0, snow_line=44.0, scale=1.0,
                     dirt=(0.50, 0.39, 0.27), rut=(0.38, 0.29, 0.20), road_tint=(1, 1, 1), dsurf="dirt", dlabel="GRAVEL ROAD",
                     trees=18, tree="oak", cactus=0, snowmen=0, water=False, berm=False, weather="auto"),
    "snow": dict(off="snow", name="SNOWY", desc="Snow everywhere: white peaks, snowy pines, snowmen. Drive off the road across the snow.",
                 ground=(0.88, 0.90, 0.95), rock=(0.58, 0.62, 0.68), rock_from=12.0, snow_line=30.0, scale=1.0,
                 dirt=(0.88, 0.91, 0.95), rut=(0.62, 0.67, 0.74), road_tint=(0.80, 0.84, 0.92), dsurf="snow", dlabel="SNOWY ROAD",
                 trees=16, tree="snowpine", cactus=0, snowmen=2, water=False, berm=True, weather="snow"),
    "desert": dict(off="sand", name="DESERT", desc="Sand dunes, red rock, a few cacti and the odd lake. Drive off the road across the sand.",
                   ground=(0.82, 0.68, 0.42), rock=(0.70, 0.40, 0.24), rock_from=8.0, snow_line=999.0, scale=0.5,
                   dirt=(0.80, 0.66, 0.42), rut=(0.64, 0.50, 0.30), road_tint=(1.0, 0.95, 0.85), dsurf="dirt", dlabel="SAND TRACK",
                   trees=0, tree=None, cactus=4, snowmen=0, water=True, berm=False, weather="clear"),
    "city": dict(off="sidewalk", name="CITY", desc="Straight roads between tall buildings, street lights, sidewalks and traffic.",
                 ground=(0.34, 0.34, 0.36), rock=(0.34, 0.34, 0.36), rock_from=999.0, snow_line=999.0, scale=0.0,
                 dirt=(0.30, 0.30, 0.32), rut=(0.25, 0.25, 0.27), road_tint=(1, 1, 1), dsurf="road", dlabel="",
                 trees=0, tree=None, cactus=0, snowmen=0, water=False, berm=False, weather="auto",
                 straight=True, buildings=True),
}
def _theme(**kw):
    d = dict(off="meadow", ground=(0.20, 0.38, 0.15), rock=(0.44, 0.43, 0.41), rock_from=14.0, snow_line=999.0, scale=1.0,
             dirt=(0.50, 0.39, 0.27), rut=(0.38, 0.29, 0.20), road_tint=(1, 1, 1), dsurf="dirt", dlabel="GRAVEL ROAD",
             trees=0, tree="oak", cactus=0, snowmen=0, water=False, berm=False, weather="auto", shape="mountain", rocks=6)
    d.update(kw)
    return d


_RED = dict(rock=(0.72, 0.38, 0.22), rock2=(0.50, 0.26, 0.17), bands=True, rock_from=3.0, dirt=(0.70, 0.45, 0.30), rut=(0.55, 0.34, 0.22))
THEMES.update({
    "plateau": _theme(name="PLATEAU", desc="High flat tablelands with steep escarpments, dry steppe and layered red rock.", shape="plateau",
                      ground=(0.62, 0.50, 0.30), off="dirt", trees=5, tree="shrub", rocks=8, weather="clear", **_RED),
    "plain": _theme(name="PLAIN", desc="Wide open green grassland with a few trees and faint hills on the horizon.", shape="plain",
                    ground=(0.30, 0.55, 0.20), trees=4, rocks=2, weather="clear"),
    "valley": _theme(name="VALLEY", desc="A river valley between high forested walls. The river runs beside the road.", shape="valley",
                     ground=(0.22, 0.42, 0.17), trees=14, tree="pine", water="river", water_o=(14.0, 34.0), water_sides=(1,), rocks=5),
    "canyon": _theme(name="CANYON", desc="A narrow red-rock canyon with towering layered walls. Dust and dry brush.", shape="canyon",
                     ground=(0.75, 0.45, 0.28), off="dirt", trees=2, tree="shrub", cactus=1, rocks=14, weather="clear", **_RED),
    "karst": _theme(name="KARST", desc="Grey limestone pinnacles and cracked rock, with green patches between.", shape="karst",
                    ground=(0.45, 0.52, 0.30), rock=(0.72, 0.72, 0.70), rock_from=2.0, off="rough", trees=5, tree="shrub",
                    rocks=26, speck=0.15),
    "cirque": _theme(name="CIRQUE", desc="Huge bowls carved by ice: flat meadow floors under steep cliff walls and ridges.", shape="cirque",
                     ground=(0.28, 0.42, 0.22), rock=(0.50, 0.50, 0.52), rock_from=12.0, snow_line=55.0, trees=8, tree="pine", rocks=10),
    "foothills": _theme(name="FOOTHILLS", desc="Smooth golden rolling hills in front of far-off mountains.", shape="foothills",
                        ground=(0.66, 0.58, 0.26), rock=(0.55, 0.45, 0.25), rock_from=30.0, trees=6, rocks=3, weather="clear"),
    "playa": _theme(name="PLAYA", desc="A flat, dry, cracked lakebed stretching to distant mountains.", shape="playa",
                    ground=(0.72, 0.66, 0.56), rock=(0.55, 0.48, 0.40), off="dirt", speck=0.22, rocks=4, weather="clear",
                    dirt=(0.70, 0.64, 0.54), rut=(0.55, 0.50, 0.42), road_tint=(1.0, 0.97, 0.90)),
    "dunes": _theme(name="DUNES", desc="Endless orange sand dunes with sharp crests. Heavy going off the road.", shape="dunes",
                    ground=(0.90, 0.62, 0.30), rock=(0.80, 0.52, 0.25), rock_from=99.0, off="sand", speck=0.10, rocks=1, weather="clear",
                    dirt=(0.88, 0.62, 0.32), rut=(0.72, 0.48, 0.24), dlabel="SAND TRACK"),
    "mima": _theme(name="MIMA MOUNDS", desc="A field of round grassy mounds dotted with trees.", shape="mima",
                   ground=(0.30, 0.58, 0.16), trees=8, rocks=2),
    "butte": _theme(name="BUTTE", desc="Lone rock towers rising from the desert floor.", shape="butte",
                    ground=(0.78, 0.52, 0.30), off="sand", cactus=2, trees=2, tree="shrub", rocks=10, weather="clear", **_RED),
    "mesa": _theme(name="MESA", desc="Wide flat-topped red mesas with steep cliffs and sandy ground.", shape="mesa",
                   ground=(0.78, 0.52, 0.30), off="sand", cactus=3, trees=3, tree="shrub", rocks=12, weather="clear", **_RED),
    "marsh": _theme(name="MARSH", desc="Flat wetland with reeds, shallow pools and a muddy track. Mud slows you down.", shape="marsh",
                    ground=(0.32, 0.42, 0.20), rock=(0.30, 0.35, 0.20), off="mud", trees=30, tree="reed", water="marsh",
                    water_o=(10.0, 200.0), water_lvl=-1.8, water_col=(0.18, 0.38, 0.40, 0.80), rocks=1,
                    dsurf="mud", dlabel="MUDDY TRACK", dirt=(0.30, 0.24, 0.16), rut=(0.20, 0.16, 0.10)),
    "glacier": _theme(name="GLACIER", desc="A frozen world of ice, blue lakes and white peaks. Very slippery!", shape="mountain", scale=1.1,
                      ground=(0.84, 0.92, 0.97), rock=(0.55, 0.68, 0.80), rock_from=10.0, snow_line=40.0, off="ice", speck=0.08,
                      water="lakes", water_col=(0.20, 0.60, 0.80, 0.80), rocks=10, dsurf="ice", dlabel="ICY ROAD", berm=True,
                      road_tint=(0.78, 0.86, 0.95), dirt=(0.82, 0.90, 0.96), rut=(0.60, 0.74, 0.86), weather="snow"),
})
_TH = THEMES["mountain"]


def _ss(u):
    u = clamp(u, 0.0, 1.0)
    return u * u * (3.0 - 2.0 * u)


def _t_noise(o, z):
    """Smooth 2D noise 0..1: decides where the mountains, hills and open plains are."""
    v = (0.55 * math.sin(o * 0.021 + z * 0.013 + 1.3) * math.cos(z * 0.017 - o * 0.009)
         + 0.33 * math.sin(o * 0.047 - z * 0.031 + 2.1) * math.sin(z * 0.043 + o * 0.019)
         + 0.12 * math.sin(o * 0.110 + z * 0.090) * math.cos(o * 0.070 - z * 0.120))
    return 0.5 + 0.5 * v


def _rise_mountain(o, z):
    """Land height above the road: peaks and ridges at scattered places on both sides, rolling hills and open
       plains in between. Land next to the road stays gentle so the road never runs into a cliff."""
    d = abs(o)
    if d <= 9.0:
        return 0.0
    s = 1.0 if o > 0 else 2.0
    n = _t_noise(o, z + s * 500.0)                          # each side has its own pattern
    m = clamp((n - 0.43) / 0.30, 0.0, 1.0) ** 1.4           # 0 on plains .. 1 on a mountain
    peak = 48.0 + 26.0 * (0.5 + 0.5 * math.sin(o * 0.05 + z * 0.037))
    hills = max(0.0, 3.0 + 3.5 * math.sin(o * 0.06 + z * 0.045) * math.sin(o * 0.031 - z * 0.071))
    amp = hills + peak * m
    setback = 22.0 + 40.0 * (0.5 + 0.5 * math.sin(z / 210.0 + s * 2.3))
    fade = _ss((d - 9.0) / max(setback, 1.9 * amp))
    far = 1.0 - _ss((d - 190.0) / 80.0)                     # flatten out again at the edge of the map
    return fade * far * amp


def _side(o):
    return 1.0 if o > 0 else 2.0


def _rise_flat(o, z, thr, wid, top, low_amp, setback):
    """Flat-topped land (plateau / mesa / butte): steep sides, level tops."""
    d = abs(o)
    if d <= 9.0:
        return 0.0
    s = _side(o)
    n = _t_noise(o, z + s * 500.0)
    t = _ss((n - thr) / wid)
    tp = top * (0.85 + 0.3 * math.sin(o * 0.021 + z * 0.017 + s))
    low = low_amp * (0.5 + 0.5 * math.sin(o * 0.06 + z * 0.045))
    return _ss((d - 9.0) / setback) * (1.0 - _ss((d - 210.0) / 65.0)) * (low + t * tp)


def _rise_plain(o, z):
    d = abs(o)
    if d <= 9.0:
        return 0.0
    s = _side(o)
    h = max(0.0, 2.2 + 1.8 * math.sin(o * 0.05 + z * 0.037) * math.sin(o * 0.021 - z * 0.05))
    far = _ss((d - 120.0) / 90.0) * (1.0 - _ss((d - 240.0) / 40.0)) * 14.0 * (0.4 + _t_noise(o, z + s * 500.0))
    return _ss((d - 9.0) / 14.0) * h + far


def _rise_valley(o, z):
    d = abs(o)
    if d <= 9.0:
        return 0.0
    s = _side(o)
    n = _t_noise(o, z + s * 500.0)
    wall = _ss((d - 34.0) / 60.0) * (46.0 + 24.0 * n + 14.0 * math.sin(z / 130.0 + s))
    near = _ss((d - 9.0) / 14.0) * (2.0 + 1.5 * math.sin(o * 0.06 + z * 0.05))
    return near + wall * (1.0 - _ss((d - 200.0) / 75.0))


def _rise_canyon(o, z):
    d = abs(o)
    if d <= 9.0:
        return 0.0
    s = _side(o)
    w = 16.0 + 10.0 * (0.5 + 0.5 * math.sin(z / 170.0 + s * 1.3))          # canyon width changes along the road
    top = 42.0 + 16.0 * math.sin(z / 90.0 + s) + 10.0 * _t_noise(o, z + s * 500.0)
    floor = 0.6 * (0.5 + 0.5 * math.sin(o * 0.2 + z * 0.1)) * _ss((d - 9.0) / 6.0)
    return floor + _ss((d - w) / 6.0) * (top + 3.0 * math.sin(o * 0.08 + z * 0.06)) * (1.0 - _ss((d - 200.0) / 75.0))


def _rise_karst(o, z):
    d = abs(o)
    if d <= 9.0:
        return 0.0
    n = _t_noise(o, z + _side(o) * 500.0)
    spikes = max(0.0, math.sin(o * 0.28 + z * 0.19) * math.sin(o * 0.15 - z * 0.31) + 0.35 * math.sin(o * 0.5 + z * 0.43))
    base = 4.0 + 14.0 * max(0.0, n - 0.4)
    return _ss((d - 9.0) / 18.0) * (1.0 - _ss((d - 200.0) / 75.0)) * (base * 0.6 + spikes * (5.0 + 8.0 * n))


def _rise_cirque(o, z):
    d = abs(o)
    if d <= 9.0:
        return 0.0
    s = _side(o)
    zc = round((z - s * 120.0) / 360.0) * 360.0 + s * 120.0                 # centre of the nearest bowl
    oc = (1.0 if o > 0 else -1.0) * (100.0 + 30.0 * math.sin(zc / 260.0))
    dist = math.hypot(o - oc, (z - zc) * 0.9)
    wall = _ss((dist - 52.0) / 26.0) * (1.0 - _ss((dist - 86.0) / 70.0))    # flat bowl floor, steep head wall, ridge
    ridge = (74.0 + 16.0 * math.sin(zc * 0.013 + s)) * wall * _ss((d - 9.0) / 18.0)
    near = _ss((d - 9.0) / 14.0) * (2.0 + 1.5 * math.sin(o * 0.07 + z * 0.05))
    return near + ridge * (1.0 - _ss((d - 210.0) / 65.0))


def _rise_foothills(o, z):
    d = abs(o)
    if d <= 9.0:
        return 0.0
    s = _side(o)
    h = (10.0 * (0.5 + 0.5 * math.sin(o * 0.018 + z * 0.011 + s)) * (0.6 + 0.4 * math.sin(z * 0.02 - o * 0.013))
         + 8.0 * (0.5 + 0.5 * math.sin(o * 0.03 - z * 0.017 + 1.0)))
    mt = _ss((d - 150.0) / 90.0) * (1.0 - _ss((d - 240.0) / 40.0)) * 40.0 * (0.4 + _t_noise(o, z + s * 500.0))
    return _ss((d - 9.0) / 24.0) * h + mt


def _rise_playa(o, z):
    d = abs(o)
    if d <= 9.0:
        return 0.0
    rim = _ss((d - 140.0) / 70.0) * (1.0 - _ss((d - 240.0) / 40.0)) * 28.0 * (0.4 + _t_noise(o, z + _side(o) * 500.0))
    return _ss((d - 9.0) / 20.0) * 0.4 * (0.5 + 0.5 * math.sin(o * 0.1 + z * 0.07)) + rim


def _rise_dunes(o, z):
    d = abs(o)
    if d <= 9.0:
        return 0.0
    n = _t_noise(o, z + _side(o) * 500.0)
    ph = o * 0.045 + z * 0.03 + 2.0 * math.sin(z * 0.011 + o * 0.004)
    dune = (8.0 + 10.0 * n) * abs(math.sin(ph)) * (0.6 + 0.4 * math.sin(o * 0.02 - z * 0.017 + 1.0))   # sharp crests
    return _ss((d - 9.0) / 18.0) * (1.0 - _ss((d - 210.0) / 65.0)) * (dune + 2.5 * max(0.0, math.sin(o * 0.11 + z * 0.09)))


def _rise_mima(o, z):
    d = abs(o)
    if d <= 9.0:
        return 0.0
    u, v = o / 22.0, z / 22.0
    iu, iv = round(u), round(v)
    fu = u - iu - 0.10 * math.sin(iu * 12.9898 + iv * 78.233)
    fv = v - iv - 0.10 * math.sin(iu * 39.346 + iv * 11.135)
    b = max(0.0, 1.0 - (fu * fu + fv * fv) * 7.0)
    mound = (b ** 1.4) * (3.5 + 2.0 * abs(math.sin(iu * 7.1 + iv * 3.3))) * _ss((d - 9.0) / 10.0) * (1.0 - _ss((d - 70.0) / 50.0))
    far = _ss((d - 120.0) / 100.0) * (1.0 - _ss((d - 240.0) / 40.0)) * 22.0 * (0.4 + _t_noise(o, z))
    return mound + far + _ss((d - 9.0) / 20.0) * 1.2


def _rise_marsh(o, z):
    d = abs(o)
    if d <= 9.0:
        return 0.0
    base = max(0.0, 0.7 + 0.9 * math.sin(o * 0.07 + z * 0.05) * math.sin(o * 0.03 - z * 0.06))
    far = _ss((d - 170.0) / 80.0) * (1.0 - _ss((d - 250.0) / 30.0)) * 16.0 * (0.4 + _t_noise(o, z + _side(o) * 500.0))
    return _ss((d - 9.0) / 12.0) * base + far


_SHAPES = {
    "mountain": _rise_mountain,
    "plateau": lambda o, z: _rise_flat(o, z, 0.53, 0.10, 36.0, 3.0, 36.0),
    "mesa": lambda o, z: _rise_flat(o, z, 0.55, 0.07, 26.0, 2.0, 30.0),
    "butte": lambda o, z: _rise_flat(o, z, 0.66, 0.035, 46.0, 1.5, 34.0),
    "plain": _rise_plain, "valley": _rise_valley, "canyon": _rise_canyon, "karst": _rise_karst,
    "cirque": _rise_cirque, "foothills": _rise_foothills, "playa": _rise_playa, "dunes": _rise_dunes,
    "mima": _rise_mima, "marsh": _rise_marsh,
}


def _t_rise0(o, z):
    return _SHAPES[_TH.get("shape", "mountain")](o, z)


def t_rise(o, z):
    """Land height above the road at sideways distance o (shape + scale come from the scenery theme)."""
    r = _t_rise0(o, z) * _TH["scale"]
    wt = _TH.get("water")
    if wt:
        d = abs(o)
        if wt is True or wt == "lakes":                       # sunken basins that fill with water
            if 12.0 < d < 44.0:
                s = 1.0 if o > 0 else 2.0
                zz = min(1.0, max(0.0, 2.2 * math.sin(z / 70.0 + s * 1.7) - 0.6))
                r -= 13.0 * zz * (1.0 - abs(d - 28.0) / 16.0)
        elif wt == "river":                                   # a river beside the road (one side)
            if 14.0 < o < 32.0:
                r -= 14.0 * max(0.0, 1.0 - abs(o - 23.0) / 9.0)
        elif wt == "marsh":                                   # wet pits all over the flat land
            if d > 11.0:
                pit = _ss((_t_noise(o * 1.7, z * 1.7 + 300.0) - 0.52) / 0.18)
                r -= 5.5 * pit * _ss((d - 11.0) / 8.0)
    return r


def t_sect(z):
    if _TH.get("straight"):
        return "tar"
    return ("tar", "broken", "tar", "dirt")[int(math.floor(z / 180.0)) % 4]


def t_color(rise, o, z):
    th = _TH
    n = 0.5 + 0.5 * math.sin(o * 0.37 + z * 0.23) * math.sin(z * 0.11 - o * 0.17)
    kg, kr = 0.85 + 0.30 * n, 0.92 + 0.16 * n
    g0, r0 = th["ground"], th["rock"]
    grass = (min(1.0, g0[0] * kg), min(1.0, g0[1] * kg), min(1.0, g0[2] * kg))
    rock = (min(1.0, r0[0] * kr), min(1.0, r0[1] * kr), min(1.0, r0[2] * kr))
    c = _lerp3(grass, rock, clamp((rise - th["rock_from"]) / 14.0, 0.0, 1.0))
    if th.get("bands"):                                       # rock layers (canyon, mesa, butte, plateau)
        k = 0.5 + 0.5 * math.sin(rise * 0.8 + z * 0.01)
        c = _lerp3(c, th["rock2"], 0.55 * k * clamp((rise - 1.5) / 5.0, 0.0, 1.0))
    if th.get("speck"):                                       # cracked mud / ice crevasses / limestone texture
        sp = th["speck"] * (0.5 + 0.5 * math.sin(o * 1.7 + z * 0.3) * math.sin(z * 1.3 - o * 0.5))
        c = (c[0] * (1.0 - sp), c[1] * (1.0 - sp), c[2] * (1.0 - sp * 0.8))
    return _lerp3(c, (0.93, 0.95, 0.98), clamp((rise - th["snow_line"]) / 10.0, 0.0, 1.0))


_PQ = []


def draw_pine(x, y0, z, h, snow=False):
    if not _PQ:
        _PQ.append(gluNewQuadric())
    q = _PQ[0]
    glPushMatrix()
    glTranslatef(x, y0, z)
    glColor3f(0.30, 0.20, 0.12)
    glPushMatrix(); glScalef(0.7, h * 0.35, 0.7); glCallList(LISTS["trunk"]); glPopMatrix()
    for i in range(3):
        r = (1.7 - 0.45 * i) * (0.8 + h * 0.08)
        glPushMatrix()
        glTranslatef(0, h * (0.25 + 0.25 * i), 0)
        glRotatef(-90, 1, 0, 0)
        if snow and i > 0:
            glColor3f(0.93, 0.95, 0.98)
        else:
            glColor3f(0.07 + 0.02 * i, 0.26 + 0.03 * i, 0.10)
        gluCylinder(q, r, 0.0, h * 0.42, 8, 1)
        glPopMatrix()
    glPopMatrix()


def draw_cactus(x, y0, z, h):
    glColor3f(0.20, 0.50, 0.22)
    draw_box(x - 0.25, y0, z - 0.25, x + 0.25, y0 + h, z + 0.25)
    draw_box(x + 0.25, y0 + h * 0.45, z - 0.15, x + 0.95, y0 + h * 0.45 + 0.3, z + 0.15)
    draw_box(x + 0.75, y0 + h * 0.45, z - 0.15, x + 1.05, y0 + h * 0.8, z + 0.15)
    draw_box(x - 0.95, y0 + h * 0.3, z - 0.15, x - 0.25, y0 + h * 0.3 + 0.3, z + 0.15)
    draw_box(x - 0.95, y0 + h * 0.3, z - 0.15, x - 0.65, y0 + h * 0.65, z + 0.15)


def draw_reed(x, y0, z, h):
    glColor3f(0.45, 0.55, 0.25)
    for dx, dz, hh in ((0.0, 0.0, 1.0), (0.18, 0.1, 0.8), (-0.15, 0.12, 0.9), (0.05, -0.18, 0.7)):
        draw_box(x + dx - 0.03, y0, z + dz - 0.03, x + dx + 0.03, y0 + h * hh, z + dz + 0.03)


def draw_snowman(x, y0, z, yaw):
    glPushMatrix()
    glTranslatef(x, y0, z)
    glRotatef(yaw, 0, 1, 0)
    glColor3f(0.96, 0.97, 1.0)
    for (r, yy) in ((0.62, 0.55), (0.45, 1.35), (0.32, 1.95)):
        glPushMatrix(); glTranslatef(0, yy, 0); glScalef(r, r, r); glCallList(LISTS["crown"]); glPopMatrix()
    glColor3f(0.95, 0.5, 0.1)
    draw_box(-0.05, 1.93, 0.25, 0.05, 2.0, 0.65)
    glColor3f(0.08, 0.08, 0.08)
    draw_box(-0.17, 2.05, 0.28, -0.1, 2.12, 0.32)
    draw_box(0.1, 2.05, 0.28, 0.17, 2.12, 0.32)
    draw_box(-0.3, 2.22, -0.3, 0.3, 2.3, 0.3)
    draw_box(-0.2, 2.3, -0.2, 0.2, 2.62, 0.2)
    glColor3f(0.35, 0.22, 0.12)
    draw_box(-1.1, 1.4, -0.05, -0.4, 1.46, 0.05)
    draw_box(0.4, 1.4, -0.05, 1.1, 1.46, 0.05)
    glPopMatrix()


_RAMPS_ON = [False]
_RAMP_CACHE = {}


def _ramps_for_chunk(k):
    """Jump ramps of one chunk (stunt mode only): (o0, o1, z0, z1, height) in road coordinates."""
    r = _RAMP_CACHE.get(k)
    if r is None:
        r = []
        if _RAMPS_ON[0] and k >= 1:
            rnd = random.Random(k * 104729 + SEED)
            z0 = k * T_CH
            for _ in range(2):
                big = rnd.random() < 0.3
                L, H, Wd = (16.0, 5.2, 9.0) if big else (10.0, 2.8, 7.0)
                z = z0 + rnd.uniform(3.0, T_CH - L - 3.0)
                if rnd.random() < 0.65 or _TH.get("buildings"):
                    oc = rnd.uniform(-2.5, 2.5)
                else:
                    oc = rnd.choice((-1, 1)) * rnd.uniform(14.0, 40.0)
                if all(abs(z - q[2]) > 22.0 for q in r):
                    r.append((oc - Wd / 2, oc + Wd / 2, z, z + L, H))
        _RAMP_CACHE[k] = r
    return r


def _ramp_add(o, z):
    for (o0, o1, z0, z1, hh) in _ramps_for_chunk(int(math.floor(z / T_CH))):
        if o0 <= o <= o1 and z0 <= z <= z1:
            return hh * (z - z0) / (z1 - z0)
    return 0.0


def _ramp_vtx(o, z, up):
    return (t_x(o, z), t_hy(z) + t_rise(o, z) + up, z)


class TerrainWorld:
    kind = "terrain"
    bounds = None

    def __init__(self):
        self.lists = {}
        self.data = {}
        for k in range(-3, 9):
            self.lists[k] = self._build(k)

    # ------------------------------------------------------------ queries
    @staticmethod
    def height(x, z):
        o = (x - t_cx(z)) / t_s(z)
        h = t_hy(z) + t_rise(o, z)
        if _RAMPS_ON[0]:
            h += _ramp_add(o, z)
        return h

    def set_ramps(self, on):
        """Jump ramps on / off (monster stunts)."""
        if _RAMPS_ON[0] == bool(on):
            return
        _RAMPS_ON[0] = bool(on)
        _RAMP_CACHE.clear()
        for l in self.lists.values():
            glDeleteLists(l, 1)
        self.lists.clear()
        for k in range(-3, 9):
            self.lists[k] = self._build(k)

    def slope(self, x, z, h, d=2.0):
        fx, fz = math.sin(h), math.cos(h)
        return clamp((self.height(x + fx * d, z + fz * d) - self.height(x - fx * d, z - fz * d)) / (2 * d), -2.0, 2.0)

    def surface(self, x, z):
        if _TH.get("straight"):
            return "road" if abs(x) <= T_HW else "sidewalk"
        if abs(x - t_cx(z)) > T_HW * t_s(z):
            return _TH.get("off", "grass")
        return {"tar": "road", "broken": "rough", "dirt": _TH["dsurf"]}[t_sect(z)]

    @staticmethod
    def bump(x, z, surf):
        if surf == "rough":
            return 0.10 * math.sin(z * 1.9) * math.cos(x * 1.3 + z * 0.4)
        if surf == "dirt":
            return 0.07 * math.sin(z * 2.3 + x) * math.cos(x * 1.7)
        if surf == "snow":
            return 0.04 * math.sin(z * 1.1 + x * 0.5)
        if surf in ("meadow", "sand", "mud", "ice"):
            return 0.07 * math.sin(z * 0.9 + x * 0.6) * math.cos(x * 0.8 - z * 0.3)
        return 0.0

    def set_theme(self, key):
        """Switch scenery (mountain / snow / desert / forest) and rebuild the visible terrain."""
        global _TH
        th = THEMES[key]
        if th is _TH and self.lists:
            return
        _TH = th
        for l in self.lists.values():
            glDeleteLists(l, 1)
        self.lists.clear()
        self.data.clear()
        for k in range(-3, 9):
            self.lists[k] = self._build(k)

    def spawn_pose(self, mode=None):
        return -3.6 * TRAFFIC_SIDE, 0.0, 0.0

    def respawn_pose(self, x, z, h):
        sign = 1.0 if math.cos(h) >= 0 else -1.0
        return t_cx(z) - sign * 3.6 * TRAFFIC_SIDE * t_s(z), z, math.atan2(sign * t_dcx(z), sign)

    def _data(self, k):
        d = self.data.get(k)
        if d is None:
            rnd = random.Random(k * 7919 + SEED)
            z0 = k * T_CH
            sect = t_sect(z0)
            pots, rocks = [], []
            bld, lamps = self._city_data(rnd, z0) if _TH.get("buildings") else ([], [])
            if sect == "broken":
                for _ in range(9):
                    z = z0 + rnd.uniform(0, T_CH)
                    pots.append((t_x(rnd.uniform(-5.8, 5.8), z), z, rnd.uniform(0.5, 1.0)))
            for _ in range(2 if sect == "dirt" else 1 if sect == "broken" else 0):
                z = z0 + rnd.uniform(5, T_CH - 5)
                rocks.append((t_x(rnd.uniform(-5.0, 5.0), z), z, rnd.uniform(0.7, 1.1)))
            for _ in range(0 if bld else _TH.get("rocks", 6)):
                z = z0 + rnd.uniform(0, T_CH)
                rocks.append((t_x(rnd.choice((-1, 1)) * rnd.uniform(9.5, 70.0), z), z, rnd.uniform(0.7, 1.9)))
            props, solid = self._props(rnd, z0)
            d = dict(sect=sect, pots=pots, rocks=rocks, bld=bld, lamps=lamps, props=props, solid=solid)
            self.data[k] = d
        return d

    def _props(self, rnd, z0):
        """Trees, cacti and snowmen of one chunk, spread over the land on both sides of the road."""
        th = _TH
        out, solid = [], []

        def spot(o, z):
            r = t_rise(o, z)
            return -1.0 < r < 26.0

        for side in (-1, 1):
            for _ in range(th["trees"]):
                o, z = side * rnd.uniform(11.0, 100.0), z0 + rnd.uniform(0, T_CH)
                if spot(o, z):
                    x = t_x(o, z)
                    if th["tree"] == "oak":
                        out.append(("oak", x, z, rnd.uniform(2.5, 4.5), rnd.uniform(1.8, 3.2), rnd.uniform(0.0, 0.1)))
                        solid.append((x, z, 0.5))
                    elif th["tree"] == "shrub":
                        out.append(("oak", x, z, rnd.uniform(0.7, 1.3), rnd.uniform(0.8, 1.4), rnd.uniform(0.2, 0.5)))
                        solid.append((x, z, 0.3))
                    elif th["tree"] == "reed":
                        out.append(("reed", x, z, rnd.uniform(1.2, 2.2)))
                    else:
                        out.append(("pine", x, z, rnd.uniform(3.5, 6.5), th["tree"] == "snowpine"))
                        solid.append((x, z, 0.5))
            for _ in range(th["cactus"]):
                o, z = side * rnd.uniform(10.0, 120.0), z0 + rnd.uniform(0, T_CH)
                if spot(o, z):
                    x = t_x(o, z)
                    out.append(("cactus", x, z, rnd.uniform(1.8, 3.2)))
                    solid.append((x, z, 0.6))
            for _ in range(th["snowmen"]):
                o, z = side * rnd.uniform(9.5, 13.5), z0 + rnd.uniform(0, T_CH)
                x = t_x(o, z)
                out.append(("snowman", x, z, rnd.uniform(0, 360)))
                solid.append((x, z, 0.6))
        return out, solid

    def _city_data(self, rnd, z0):
        """Buildings (two rows each side of a straight road) and street lights for one chunk."""
        bld, lamps = [], []
        for side in (-1, 1):
            for row, (off, dmin, dmax, hmin, hmax) in enumerate(((13.5, 14.0, 24.0, 14.0, 70.0), (42.0, 18.0, 30.0, 40.0, 120.0))):
                zc = z0 + rnd.uniform(0.0, 4.0)
                while zc < z0 + T_CH - 10.0:
                    zb = min(zc + rnd.uniform(14.0, 28.0), z0 + T_CH - 1.0)
                    if zb - zc >= 8.0:
                        dep, h = rnd.uniform(dmin, dmax), rnd.uniform(hmin, hmax)
                        xa, xb = (off, off + dep) if side > 0 else (-off - dep, -off)
                        style, tint = random_style(rnd, h)
                        bld.append((xa, zc, xb, zb, h, row, style, tint))
                    zc = zb + rnd.uniform(3.0, 8.0)
            for i in range(2):
                lamps.append((side * 8.6, z0 + 10.0 + i * 30.0, side))
        return bld, lamps

    def potholes_near(self, x, z):
        k = int(math.floor(z / T_CH))
        for kk in (k - 1, k, k + 1):
            for i, (px, pz, r) in enumerate(self._data(kk)["pots"]):
                if abs(px - x) < 4 and abs(pz - z) < 4:
                    yield (kk, i), px, pz, r

    def query(self, x, z, r):
        c, s = t_cx(z), t_s(z)
        lim = 40.0 if _TH.get("buildings") else 262.0          # the whole land is drivable, only the map edge is a wall
        out = [("b", c + lim * s, z - 6.0, c + 400.0 * s, z + 6.0, 400.0), ("b", c - 400.0 * s, z - 6.0, c - lim * s, z + 6.0, 400.0)]
        k = int(math.floor(z / T_CH))
        for kk in (k - 1, k, k + 1):
            for (rx, rz, rr) in self._data(kk)["rocks"]:
                if abs(rx - x) < 8 and abs(rz - z) < 8:
                    out.append(("c", rx, rz, rr * 0.85))
            for (sx_, sz_, sr_) in self._data(kk)["solid"]:
                if abs(sx_ - x) < 8 and abs(sz_ - z) < 8:
                    out.append(("c", sx_, sz_, sr_))
            for b in self._data(kk)["bld"]:
                if b[5] == 0 and b[3] > z - 8.0 and b[1] < z + 8.0 and abs((b[0] + b[2]) * 0.5 - x) < 40.0:
                    out.append(("b", b[0], b[1], b[2], b[3], b[4]))
        return out

    # ------------------------------------------------------------ drawing
    def draw(self, eye, look):
        k0 = int(math.floor(eye[2] / T_CH))
        built = 0
        for k in range(k0 - 8, k0 + 10):
            if k not in self.lists:
                if built >= 3:
                    continue
                self.lists[k] = self._build(k)
                built += 1
            glCallList(self.lists[k])
        for k in [k for k in self.lists if k < k0 - 12 or k > k0 + 16]:
            glDeleteLists(self.lists.pop(k), 1)
        if _TH.get("buildings") and daylight() < 0.6:
            self._draw_lamps(k0)

    def _draw_lamps(self, k0):
        """Street lights glow at night: halo on the lamp and a pool of light on the road."""
        a = clamp((0.6 - daylight()) * 2.0, 0.0, 1.0)
        rx, ry, rz = CAM["right"]
        ux, uy, uz = CAM["up"]
        glDisable(GL_LIGHTING)
        glDisable(GL_TEXTURE_2D)
        glDepthMask(GL_FALSE)
        glEnable(GL_BLEND)
        glBlendFunc(GL_SRC_ALPHA, GL_ONE)
        for k in range(k0 - 3, k0 + 8):
            for (lx, lz, side) in self._data(k)["lamps"]:
                hx, hy_ = lx - side * 1.8, 6.85
                glBegin(GL_TRIANGLE_FAN)
                glColor4f(1.0, 0.86, 0.55, 0.30 * a)
                glVertex3f(hx, 0.14, lz)
                glColor4f(1.0, 0.86, 0.55, 0.0)
                for i in range(13):
                    ang = i * math.pi * 2 / 12
                    glVertex3f(hx + math.cos(ang) * 9.0, 0.14, lz + math.sin(ang) * 9.0)
                glEnd()
                glBegin(GL_QUADS)
                for r, al in ((0.5, 0.95), (1.6, 0.30)):
                    glColor4f(1.0, 0.93, 0.7, al * a)
                    for sx, sy in ((-1, -1), (1, -1), (1, 1), (-1, 1)):
                        glVertex3f(hx + (rx * sx + ux * sy) * r, hy_ + (ry * sx + uy * sy) * r, lz + (rz * sx + uz * sy) * r)
                glEnd()
        glDepthMask(GL_TRUE)
        glDisable(GL_BLEND)
        glEnable(GL_LIGHTING)

    def _ribbon(self, o0, o1, za, zb, lift, step=3.0):
        n = max(1, int(math.ceil((zb - za) / step)))
        glBegin(GL_QUAD_STRIP)
        glNormal3f(0, 1, 0)
        for i in range(n + 1):
            z = za + (zb - za) * i / n
            c, y, s = t_cx(z), t_hy(z) + lift, t_s(z)
            glVertex3f(c + o0 * s, y, z)
            glVertex3f(c + o1 * s, y, z)
        glEnd()

    def _build(self, k):
        d = self._data(k)
        sect = d["sect"]
        rnd = random.Random(k * 31 + 5)
        z0 = k * T_CH
        n = 20
        dz = T_CH / n
        lst = glGenLists(1)
        glNewList(lst, GL_COMPILE)
        # ---- mountains / ground ----
        rows = []
        for r in range(n + 1):
            z = z0 + r * dz
            c, hy, sc = t_cx(z), t_hy(z), t_s(z)
            row = []
            for o in T_COLS:
                rise = t_rise(o, z)
                x = c + o * sc
                e = 1.5
                hx = self.height(x + e, z) - self.height(x - e, z)
                hz = self.height(x, z + e) - self.height(x, z - e)
                ln = math.sqrt(hx * hx + hz * hz + 4 * e * e)
                row.append((x, hy + rise, z, (-hx / ln, 2 * e / ln, -hz / ln), t_color(rise, o, z)))
            rows.append(row)
        glBegin(GL_QUADS)
        for r in range(n):
            for ci in range(len(T_COLS) - 1):
                for (rr, cc) in ((r, ci), (r + 1, ci), (r + 1, ci + 1), (r, ci + 1)):
                    x, y, z, nm, col = rows[rr][cc]
                    glColor3f(*col)
                    glNormal3f(*nm)
                    glVertex3f(x, y, z)
        glEnd()
        # ---- road surface ----
        z1 = z0 + T_CH
        glEnable(GL_POLYGON_OFFSET_FILL)
        glPolygonOffset(-2.0, -2.0)
        if sect == "dirt":
            glColor3f(*_TH["dirt"])
            self._ribbon(-T_HW, T_HW, z0, z1, 0.03)
            glColor3f(*_TH["rut"])                              # wheel ruts / tyre tracks
            for o in (-3.9, -2.3, 2.3, 3.9):
                self._ribbon(o - 0.35, o + 0.35, z0, z1, 0.05)
        else:
            glEnable(GL_TEXTURE_2D)
            glBindTexture(GL_TEXTURE_2D, TEX["asphalt"])
            glColor3f(*_TH["road_tint"])
            glBegin(GL_QUAD_STRIP)
            glNormal3f(0, 1, 0)
            for i in range(n + 1):
                z = z0 + i * dz
                c, y, sc = t_cx(z), t_hy(z) + 0.03, t_s(z)
                glTexCoord2f(-T_HW / 6.0, z / 6.0); glVertex3f(c - T_HW * sc, y, z)
                glTexCoord2f(T_HW / 6.0, z / 6.0); glVertex3f(c + T_HW * sc, y, z)
            glEnd()
            glDisable(GL_TEXTURE_2D)
            if sect == "broken":
                for _ in range(7):                              # worn patches and cracks
                    za = z0 + rnd.uniform(0, T_CH - 6)
                    oa = rnd.uniform(-6.0, 3.0)
                    glColor3f(0.30, 0.30, 0.32) if rnd.random() < 0.5 else glColor3f(0.17, 0.17, 0.18)
                    self._ribbon(oa, oa + rnd.uniform(1.5, 4.0), za, za + rnd.uniform(2.0, 6.0), 0.05)
                glColor3f(0.05, 0.05, 0.05)
                for _ in range(5):
                    za = z0 + rnd.uniform(0, T_CH - 8)
                    oa = rnd.uniform(-6.0, 6.0)
                    self._ribbon(oa, oa + 0.08, za, za + rnd.uniform(3.0, 8.0), 0.06)
            # markings
            glColor3f(0.93, 0.93, 0.90)
            for sgn in (-1, 1):
                self._ribbon(sgn * (T_HW - 0.45), sgn * (T_HW - 0.30), z0, z1, 0.07)
            if sect == "tar":
                glColor3f(0.96, 0.76, 0.10)
                for zz in range(int(z0), int(z1), 9):
                    self._ribbon(-0.10, 0.10, zz, zz + 4.5, 0.07, 4.5)
            else:
                glColor3f(0.72, 0.72, 0.70)
                for zz in range(int(z0), int(z1), 12):
                    self._ribbon(-0.10, 0.10, zz, zz + 3.0, 0.07, 3.0)
        if _TH.get("buildings"):                                # pavements with a darker kerb line
            glColor3f(0.60, 0.60, 0.62)
            for sgn in (-1, 1):
                self._ribbon(sgn * T_HW, sgn * 12.5, z0, z1, 0.06)
            glColor3f(0.40, 0.40, 0.43)
            for sgn in (-1, 1):
                self._ribbon(sgn * T_HW, sgn * (T_HW + 0.35), z0, z1, 0.10)
        if _TH["berm"] and sect != "dirt":                      # snow banked along the road edges
            glColor3f(0.93, 0.95, 0.98)
            for sgn in (-1, 1):
                self._ribbon(sgn * 5.4, sgn * (T_HW + 0.2), z0, z1, 0.09)
        # potholes
        glColor3f(0.04, 0.04, 0.045)
        for (px, pz, r) in d["pots"]:
            py = self.height(px, pz) + 0.09
            glBegin(GL_TRIANGLE_FAN)
            glNormal3f(0, 1, 0)
            glVertex3f(px, py, pz)
            for i in range(10):
                a = i * 2 * math.pi / 9
                glVertex3f(px + math.cos(a) * r, py, pz + math.sin(a) * r * 0.8)
            glEnd()
        glDisable(GL_POLYGON_OFFSET_FILL)
        # ---- rocks ----
        for (rx, rz, rr) in d["rocks"]:
            kk = 0.85 + 0.3 * rnd.random()
            glColor3f(min(1.0, _TH["rock"][0] * kk), min(1.0, _TH["rock"][1] * kk), min(1.0, _TH["rock"][2] * kk))
            glPushMatrix()
            glTranslatef(rx, self.height(rx, rz) + rr * 0.3, rz)
            glRotatef(rnd.uniform(0, 360), 0, 1, 0)
            glScalef(rr, rr * 0.75, rr * 1.15)
            glCallList(LISTS["crown"])
            glPopMatrix()
        for (xa, za, xb, zb, h, row, style, tint) in d["bld"]:   # city: the buildings
            tbox(xa, za, xb, zb, -0.4, h, style, tint, rnd, h > 70)
        for (lx, lz, side) in d["lamps"]:                       # street light poles (the lamp glow is added at night)
            glColor3f(0.25, 0.26, 0.28)
            draw_box(lx - 0.1, 0.0, lz - 0.1, lx + 0.1, 7.2, lz + 0.1)
            draw_box(min(lx, lx - side * 1.8), 7.0, lz - 0.06, max(lx, lx - side * 1.8), 7.2, lz + 0.06)
            glColor3f(0.85, 0.85, 0.8)
            draw_box(lx - side * 1.8 - 0.35, 6.85, lz - 0.2, lx - side * 1.8 + 0.35, 7.0, lz + 0.2)
        for (o0, o1, za, zb, hh) in _ramps_for_chunk(k):         # jump ramps
            L = zb - za
            ln = math.hypot(L, hh)
            nn = max(3, int(L / 2.5))
            glColor3f(0.92, 0.58, 0.16)
            glBegin(GL_QUADS)
            glNormal3f(0.0, L / ln, -hh / ln)
            for i in range(nn):
                a_, b_ = i / nn, (i + 1) / nn
                glVertex3f(*_ramp_vtx(o0, za + L * a_, hh * a_ + 0.06)); glVertex3f(*_ramp_vtx(o0, za + L * b_, hh * b_ + 0.06))
                glVertex3f(*_ramp_vtx(o1, za + L * b_, hh * b_ + 0.06)); glVertex3f(*_ramp_vtx(o1, za + L * a_, hh * a_ + 0.06))
            glEnd()
            glColor3f(1.0, 0.95, 0.1)                                # warning stripe on the lip
            glBegin(GL_QUADS)
            glNormal3f(0.0, L / ln, -hh / ln)
            for (z_a, z_b) in ((zb - 1.6, zb - 1.1), (zb - 0.7, zb - 0.2)):
                glVertex3f(*_ramp_vtx(o0, z_a, hh * (z_a - za) / L + 0.09)); glVertex3f(*_ramp_vtx(o0, z_b, hh * (z_b - za) / L + 0.09))
                glVertex3f(*_ramp_vtx(o1, z_b, hh * (z_b - za) / L + 0.09)); glVertex3f(*_ramp_vtx(o1, z_a, hh * (z_a - za) / L + 0.09))
            glEnd()
            glColor3f(0.55, 0.32, 0.10)
            glBegin(GL_QUADS)
            for o, nx in ((o0, -1.0), (o1, 1.0)):
                glNormal3f(nx, 0, 0)
                for i in range(nn):
                    a_, b_ = i / nn, (i + 1) / nn
                    glVertex3f(*_ramp_vtx(o, za + L * a_, -0.6)); glVertex3f(*_ramp_vtx(o, za + L * b_, -0.6))
                    glVertex3f(*_ramp_vtx(o, za + L * b_, hh * b_ + 0.06)); glVertex3f(*_ramp_vtx(o, za + L * a_, hh * a_ + 0.06))
            glNormal3f(0, 0, 1)
            glVertex3f(*_ramp_vtx(o0, zb, -0.6)); glVertex3f(*_ramp_vtx(o1, zb, -0.6))
            glVertex3f(*_ramp_vtx(o1, zb, hh + 0.06)); glVertex3f(*_ramp_vtx(o0, zb, hh + 0.06))
            glEnd()
        for pr in d["props"]:                                    # trees, cacti, snowmen
            kind, px, pz = pr[0], pr[1], pr[2]
            gy = self.height(px, pz)
            if kind == "oak":
                draw_tree(px, gy - 0.2, pz, pr[3], pr[4], pr[5])
            elif kind == "pine":
                draw_pine(px, gy - 0.2, pz, pr[3], pr[4])
            elif kind == "cactus":
                draw_cactus(px, gy - 0.1, pz, pr[3])
            elif kind == "reed":
                draw_reed(px, gy - 0.1, pz, pr[3])
            else:
                draw_snowman(px, gy - 0.1, pz, pr[3])
        # ---- road side marker posts ----
        for side in (-1, 1):
            for zz in (range(int(z0) + 6, int(z1), 15) if not _TH.get("buildings") else ()):
                px = t_x(side * (T_HW + 1.3), zz)
                py = self.height(px, zz)
                glColor3f(0.92, 0.92, 0.90)
                draw_box(px - 0.08, py, zz - 0.08, px + 0.08, py + 1.0, zz + 0.08)
                glColor3f(0.85, 0.12, 0.10)
                draw_box(px - 0.085, py + 0.7, zz - 0.085, px + 0.085, py + 0.85, zz + 0.085)
        if _TH["water"]:                                        # lakes: water level follows the road height
            glEnable(GL_BLEND)
            glBlendFunc(GL_SRC_ALPHA, GL_ONE_MINUS_SRC_ALPHA)
            glDepthMask(GL_FALSE)
            glColor4f(*_TH.get("water_col", (0.12, 0.42, 0.62, 0.78)))
            wo = _TH.get("water_o", (10.0, 46.0))
            for side in _TH.get("water_sides", (-1, 1)):
                glBegin(GL_QUAD_STRIP)
                glNormal3f(0, 1, 0)
                for i in range(n + 1):
                    z = z0 + i * dz
                    c, y, sc = t_cx(z), t_hy(z) + _TH.get("water_lvl", -2.6), t_s(z)
                    glVertex3f(c + side * wo[0] * sc, y, z)
                    glVertex3f(c + side * wo[1] * sc, y, z)
                glEnd()
            glDepthMask(GL_TRUE)
            glDisable(GL_BLEND)
        glEndList()
        return lst


class TerrainCar:
    """Mixed traffic on the mountain road: cars, bikes and trucks, same lane logic as the highway."""

    def __init__(self, world, rnd):
        self.world, self.rnd = world, rnd
        pool = [i for i, v in enumerate(VEHICLES) if v["cat"] != "plane"]
        wts = [{"car": 3.0, "truck": 1.4, "bike": 1.0}[VEHICLES[i]["cat"]] for i in pool]
        self.mi = rnd.choices(pool, wts)[0]
        self.color = rnd.choice(COLORS)[1]
        m = VEHICLES[self.mi]
        self.cruise = max(8.0, min(m["vmax"] * 0.36, 21.0) * rnd.uniform(0.8, 1.1))
        self.speed = self.cruise
        self.spin = self.steer_vis = self.pitch = self.y = 0.0
        self.x = self.z = self.h = 0.0
        self.braking = False
        self.oncoming = False
        self.off = 0.0
        self.last_dz = None
        self.scored = False
        self.squash, self.crushed, self.wreck_t = 0.0, False, 0.0

    def reset(self, z, oncoming):
        self.oncoming = oncoming
        self.off = (3.6 if oncoming else -3.6) * TRAFFIC_SIDE
        self.z = z
        self.x = t_x(self.off, z)
        self.speed = self.cruise
        self.last_dz, self.scored = None, False
        self.squash, self.crushed, self.wreck_t = 0.0, False, 0.0
        self._pose()

    def _pose(self):
        w = self.world
        dirn = -1.0 if self.oncoming else 1.0
        self.h = math.atan2(dirn * t_dcx(self.z), dirn)
        self.y = w.height(self.x, self.z)
        self.pitch = -math.degrees(math.atan(w.slope(self.x, self.z, self.h)))

    def circles(self):
        L = VEHICLES[self.mi]["L"]
        fx, fz = math.sin(self.h), math.cos(self.h)
        n = max(2, int(L / 2.4))
        hl = max(0.0, L * 0.5 - 0.9)
        return [(self.x + fx * hl * (1 - 2.0 * i / (n - 1)), self.z + fz * hl * (1 - 2.0 * i / (n - 1))) for i in range(n)]

    def update(self, dt, cars):
        w = self.world
        dirn = -1.0 if self.oncoming else 1.0
        if self.crushed:                                           # flattened wreck: stays where it is
            self.wreck_t += dt
            self.speed = 0.0
            self.braking = False
            self._pose()
            return
        target = self.cruise * {"road": 1.0, "rough": 0.7, "dirt": 0.75, "snow": 0.65}.get(w.surface(self.x, self.z), 0.6)
        for o in cars:
            if o is not self and o.oncoming == self.oncoming and abs(o.x - self.x) < 2.5:
                gap = (o.z - self.z) * dirn
                if 0.0 < gap < 16.0 + self.speed * 1.2:
                    target = min(target, o.speed * 0.9)
        d = t_dcx(self.z)
        if abs(t_dcx(self.z + 8.0 * dirn) - d) / 8.0 > 0.03:      # sharp turn: slow down
            target = min(target, self.cruise * 0.55)
        self.braking = self.speed > target + 0.5
        if self.speed > target:
            self.speed = max(target, self.speed - 12.0 * dt)
        else:
            self.speed = min(target, self.speed + 3.0 * dt)
        sq = math.sqrt(1.0 + d * d)
        self.z += dirn * self.speed * dt / sq
        self.x += dirn * self.speed * dt * d / sq
        self.x += (t_x(self.off, self.z) - self.x) * min(1.0, 3.0 * dt)
        kap = (t_dcx(self.z + 3.0) - d) / 3.0
        self.steer_vis = clamp(-kap * dirn * 30.0, -0.35, 0.35)
        self.spin += math.degrees(self.speed * dt / VEHICLES[self.mi]["wr"])
        self._pose()


class TerrainTraffic:
    def __init__(self, world, rnd, player, n_fwd=9, n_onc=7):
        self.world, self.rnd = world, rnd
        self.cars = []
        for k in range(n_fwd + n_onc):
            c = TerrainCar(world, rnd)
            self._place(c, k >= n_fwd, player.z + 60.0, player.z + 520.0)
            self.cars.append(c)

    def _place(self, c, onc, z0, z1):
        z = z1
        for _ in range(40):
            z = self.rnd.uniform(z0, z1)
            if not any(o is not c and o.oncoming == onc and abs(o.z - z) < 35.0 for o in self.cars):
                break
        c.reset(z, onc)

    def update(self, dt, player):
        pz = player.z
        for c in self.cars:
            c.update(dt, self.cars)
            if c.crushed and c.wreck_t > 6.0:
                self._place(c, c.oncoming, pz + 250.0, pz + 500.0)
            elif c.oncoming:
                if c.z < pz - 150.0:
                    self._place(c, True, pz + 300.0, pz + 650.0)
            elif c.z < pz - 130.0:
                self._place(c, False, pz + 250.0, pz + 500.0)
            elif c.z > pz + 700.0:
                self._place(c, False, pz - 120.0, pz - 100.0)


class TerrainMode(Mode):
    key = "terrain"
    world_key = "terrain"
    title = "ROAD TRIP"
    no_plane = True

    def setup(self):
        g, p = self.g, self.g.player
        self.traffic = TerrainTraffic(g.world, g.rnd, p)
        self.start_z = self.maxz = p.z
        self.over = self.near = self.pots = self.km = 0
        self.extra = 0.0
        self.used = set()
        self.top = 0.0
        self.alt = 0.0

    def score(self):
        return int((self.maxz - self.start_z) / 10.0 + self.extra)

    def potholes(self, kmh):
        g, p, w = self.g, self.g.player, self.g.world
        for key, px, pz, r in w.potholes_near(p.x, p.z):
            if key not in self.used and math.hypot(p.x - px, p.z - pz) < r + 0.9 and kmh > 15:
                self.used.add(key)
                self.pots += 1
                p.vx *= 0.8
                p.vz *= 0.8
                p.y += 0.3
                if kmh > 45.0:                                    # slower than 45 km/h: a jolt, but no damage
                    p.damage = min(1.0, p.damage + min(0.03, 0.004 + (kmh - 45.0) * 0.0004))
                g.cam.shake = max(g.cam.shake, 0.5)
                g.audio.play("crash_light", 0.35)
                self.popup("POTHOLE!", (255, 160, 90), 34)

    def warn(self, w, h):
        """Warning signs on the HUD: sharp turn ahead / road surface."""
        t, p = self.g.text, self.g.player
        dirn = 1.0 if math.cos(p.h) >= 0 else -1.0
        if abs(t_dcx(p.z + 30.0 * dirn) - t_dcx(p.z + 5.0 * dirn)) / 25.0 > 0.03 and abs(p.vf) > 8.0:
            blink = 0.55 + 0.45 * math.sin(self.t * 10.0)
            t.draw("SHARP TURN AHEAD!", w / 2, 150, 44, (255, 80, 60), "c", alpha=blink)
        if _TH.get("off") != "sidewalk" and abs(p.x - t_cx(p.z)) > T_HW * t_s(p.z):
            t.draw("OFF ROAD", w / 2, 116, 26, (150, 230, 150), "c")
        elif p.surf in ("rough", "dirt") and abs(p.vf) * 3.6 > 45.0 and p.model.get("kind") != "monster":
            t.draw("TOO FAST - SLOW DOWN OR YOUR CAR WILL TAKE DAMAGE", w / 2, 116, 24, (255, 90, 70), "c")
        elif p.surf in ("rough", "dirt", "snow", "ice", "mud"):
            t.draw("BROKEN ROAD" if p.surf == "rough" else _TH["dlabel"], w / 2, 116, 26, (255, 170, 100), "c")

    def run(self, dt):
        g, p, w = self.g, self.g.player, self.g.world
        self.maxz = max(self.maxz, p.z)
        dist = self.maxz - self.start_z
        kmh = abs(p.vf) * 3.6
        self.top = max(self.top, kmh)
        self.alt = 1200.0 + p.y * 10.0
        if int(dist / 1000.0) > self.km:
            self.km += 1
            g.save["coins"] = g.save.get("coins", 0) + 10
            g.audio.play("coin")
            self.popup("KM %d  +10 coins" % self.km, (255, 220, 90), 40)
        self.potholes(kmh)
        road_wear(p, kmh, dt)
        for c in self.traffic.cars:
            dz = c.z - p.z
            if c.last_dz is not None and not c.scored and c.last_dz * dz <= 0 and abs(dz) < 40:
                lat = abs(c.x - p.x)
                if c.oncoming and lat < 6.0 and kmh > 40 and p.last_hit is None:
                    c.scored = True
                    self.near += 1
                    self.extra += 50
                    self.popup("NEAR MISS  +50", (255, 235, 90), 38)
                    g.audio.play("whoosh", 0.8, -clamp((c.x - p.x) / 4.0, -1, 1))
                elif (not c.oncoming) and c.last_dz > 0 and lat < 6.0 and kmh > 30:
                    c.scored = True
                    self.over += 1
                    self.extra += 100
                    self.popup("OVERTAKE  +100", (120, 230, 255), 38)
            c.last_dz = dz
        if p.damage >= 1.0:
            km = dist / 1000.0
            stars, ln = self.g.road_result(0, self.score())
            self.finish(True, "JOURNEY OVER", ["Distance  %.2f km" % km, "Overtakes  %d   Near misses  %d" % (self.over, self.near),
                                               "Potholes hit  %d" % self.pots, "Score  %d" % self.score()] + ln, stars=stars,
                        extra=dict(score=self.score(), best_key="terrain_best", reward=int(10 * km) + 3 * self.over, road_stars=True))

    def hud(self, w, h):
        t, p = self.g.text, self.g.player
        if self.phase == "count":
            t.draw("Winding mountain road: broken tarmac, gravel, rocks and mixed traffic. Keep your lane!", w / 2, h - 90, 26, (255, 255, 255), "c")
            return
        t.draw("%d" % self.score(), w / 2, 10, 78, (255, 255, 255), "c")
        t.draw("%.2f km    ALT %d m    OVERTAKES %d" % ((self.maxz - self.start_z) / 1000.0, self.alt, self.over),
               w / 2, 80, 26, (255, 215, 90), "c")
        self.warn(w, h)

def draw_t_gate(world, x, z, t, col, size=1.0):
    glPushMatrix()
    glTranslatef(0.0, world.height(x, z), 0.0)
    draw_checkpoint(x, z, t, col, size)
    glPopMatrix()


def _gate_arrow(w, p, gx, gz, col=(1.0, 0.85, 0.15)):
    ang = wrap_angle(math.atan2(gx - p.x, gz - p.z) - p.h)
    glPushMatrix()
    glTranslatef(w / 2, 150, 0)
    glRotatef(-math.degrees(ang), 0, 0, 1)
    glColor4f(col[0], col[1], col[2], 0.95)
    glBegin(GL_TRIANGLES)
    glVertex2f(0, -30); glVertex2f(-20, 18); glVertex2f(0, 8)
    glVertex2f(0, -30); glVertex2f(20, 18); glVertex2f(0, 8)
    glEnd()
    glPopMatrix()


# =============================================================================
#  ROAD TRIP PROGRESS: stars, unlocks, daily challenge, rivals, ghosts
# =============================================================================
LANDSCAPE_PRICE = dict(mountain=0, snow=0, desert=0, city=0, plain=0, plateau=200, valley=200, foothills=250, mima=250,
                       canyon=400, karst=400, playa=400, dunes=500, butte=500, mesa=500, cirque=600, marsh=600, glacier=800)
STAR_STEPS = {0: (1500, 3500, 7000), 1: (3, 7, 12), "monster": (1500, 4000, 8000), "stunts": (1500, 4000, 8000)}
TIME_STEPS = (180.0, 155.0, 135.0)                       # time attack: finish under these for 1 / 2 / 3 stars
STYLE_NAMES = {0: "Endless drive", 1: "Gate race", 2: "Time attack", "monster": "Monster rampage", "stunts": "Monster stunts"}


def road_star_count(style, value):
    if value is None:
        return 0
    if style == 2:
        return 1 + sum(1 for t in TIME_STEPS[1:] if value <= t) if value <= 400.0 else 0
    return sum(1 for s in STAR_STEPS[style] if value >= s)


def daily_challenge(today=None):
    """One challenge per calendar day: the same for everybody that day."""
    d = today or datetime.date.today()
    r = random.Random(d.toordinal() * 7919 + 13)
    scen = r.choice([k for k in SCENERY_KEYS if k != "city"])
    style = r.choice((1, 2, 2, 0))
    ch = dict(date=d.isoformat(), scen=scen, style=style, weather=r.choice(WEATHER_MODES), tod=r.choice((1, 2, 3, 4)), reward=150)
    if style == 0:
        ch["target"] = r.choice((2500, 3500, 5000))
        ch["text"] = "Score %d points in the endless drive" % ch["target"]
    elif style == 1:
        ch["target"] = r.choice((5, 7, 9))
        ch["text"] = "Win %d gates in the gate race" % ch["target"]
    else:
        ch["target"] = r.choice((175.0, 160.0, 148.0))
        ch["text"] = "Reach the 3 km goal in under %d seconds" % ch["target"]
    return ch


class GhostCar:
    """Your best time-attack run, replayed as a ghost you can race against."""

    def __init__(self, world, mi, path):
        self.world, self.mi, self.path = world, mi, path
        self.color = (0.45, 0.75, 1.0)
        self.x = self.z = self.h = self.y = 0.0
        self.steer_vis = self.spin = self.pitch = self.speed = self.cruise = self.squash = 0.0
        self.braking = self.oncoming = self.crushed = False
        self.visible = True

    def at(self, t):
        i = t / 0.5
        k = int(i)
        if k >= len(self.path) - 1 or k < 0:
            self.visible = False
            return
        a, b = self.path[k], self.path[k + 1]
        f = i - k
        self.x, self.z = a[0] + (b[0] - a[0]) * f, a[1] + (b[1] - a[1]) * f
        self.h = a[2] + wrap_angle(b[2] - a[2]) * f
        self.y = self.world.height(self.x, self.z)
        self.speed = math.hypot(b[0] - a[0], b[1] - a[1]) / 0.5
        self.spin += self.speed * 0.02 * 60.0

    def circles(self):
        return []


class TerrainRival:
    """A computer driver racing you along the road: overtakes slow traffic, slows for sharp turns, catches up if far behind."""

    def __init__(self, world, rnd, mi, color, off, cruise, name):
        self.world, self.rnd = world, rnd
        self.mi, self.color, self.base_off, self.cruise0, self.name = mi, color, off, cruise, name
        self.cruise = cruise
        self.off, self.lane_to = off, off
        self.speed = self.spin = self.steer_vis = self.pitch = self.y = 0.0
        self.x = self.z = self.h = 0.0
        self.braking = self.oncoming = False
        self.squash, self.crushed, self.wreck_t = 0.0, False, 0.0
        self.t_lane, self.phase, self.age = 0.0, rnd.uniform(0.0, 6.28), 0.0
        self.gates, self.finish_t = 0, None

    def start(self, z):
        self.z = z
        self.x = t_x(self.off, z)
        self.speed = 0.0
        self._pose()

    def _pose(self):
        w = self.world
        self.h = math.atan2(t_dcx(self.z), 1.0)
        self.y = w.height(self.x, self.z)
        self.pitch = -math.degrees(math.atan(w.slope(self.x, self.z, self.h)))

    def circles(self):
        L = VEHICLES[self.mi]["L"]
        fx, fz = math.sin(self.h), math.cos(self.h)
        n = max(2, int(L / 2.4))
        hl = max(0.0, L * 0.5 - 0.9)
        return [(self.x + fx * hl * (1 - 2.0 * i / (n - 1)), self.z + fz * hl * (1 - 2.0 * i / (n - 1))) for i in range(n)]

    def update(self, dt, traffic, pz):
        w = self.world
        self.age += dt
        if self.crushed:                                           # flattened by a monster truck: wait, then carry on
            self.wreck_t += dt
            self.speed = 0.0
            if self.wreck_t > 4.0:
                self.crushed, self.squash, self.wreck_t, self.cruise = False, 0.0, 0.0, self.cruise0
            self._pose()
            return
        d = t_dcx(self.z)
        target = self.cruise0 * clamp(1.0 + (pz - self.z) / 400.0, 0.85, 1.12)            # rubber band
        target *= {"rough": 0.8, "dirt": 0.85, "snow": 0.8, "ice": 0.7, "mud": 0.7}.get(w.surface(self.x, self.z), 1.0)
        if abs(t_dcx(self.z + 8.0) - d) / 8.0 > 0.03:                                       # sharp turn ahead
            target = min(target, self.cruise0 * 0.55)
        self.t_lane -= dt
        if self.t_lane <= 0.0:                                                              # overtake slow traffic
            self.t_lane = 0.4
            alt = 3.6 * TRAFFIC_SIDE
            blocker = None
            for c in traffic:
                if not c.oncoming and 0.0 < c.z - self.z < 32.0 and abs(c.off - self.off) < 2.4:
                    blocker = c
                    break
            if blocker is not None:
                clear = not any(c.oncoming and -15.0 < c.z - self.z < 120.0 for c in traffic)
                self.lane_to = alt if clear else self.base_off
                if not clear:
                    self.cruise = min(self.cruise0, blocker.speed * 0.92 + 1.0)
                else:
                    self.cruise = self.cruise0
            elif self.lane_to != self.base_off and not any((not c.oncoming) and -16.0 < c.z - self.z < 10.0 for c in traffic):
                self.lane_to = self.base_off
                self.cruise = self.cruise0
            else:
                self.cruise = self.cruise0
        target = min(target, self.cruise * clamp(1.0 + (pz - self.z) / 400.0, 0.85, 1.12))
        self.braking = self.speed > target + 0.5
        if self.speed > target:
            self.speed = max(target, self.speed - 14.0 * dt)
        else:
            self.speed = min(target, self.speed + 6.0 * dt)
        self.off += (self.lane_to - self.off) * min(1.0, 2.0 * dt)
        wob = 0.35 * math.sin(self.age * 0.6 + self.phase)
        sq = math.sqrt(1.0 + d * d)
        self.z += self.speed * dt / sq
        self.x += self.speed * dt * d / sq
        self.x += (t_x(self.off + wob, self.z) - self.x) * min(1.0, 3.0 * dt)
        kap = (t_dcx(self.z + 3.0) - d) / 3.0
        self.steer_vis = clamp(-kap * 30.0, -0.35, 0.35)
        self.spin += math.degrees(self.speed * dt / VEHICLES[self.mi]["wr"])
        self._pose()


def make_rivals(g, p, speeds):
    pool = [i for i, v in enumerate(VEHICLES) if v["cat"] == "car" and v["vmax"] >= 60] or [0]
    offs, zs = (-5.4, -1.8, -3.6), (3.0, 3.0, 14.0)
    out = []
    for k, sp in enumerate(speeds):
        r = TerrainRival(g.world, g.rnd, g.rnd.choice(pool), g.rnd.choice(COLORS)[1], offs[k] * TRAFFIC_SIDE, sp, "RIVAL %d" % (k + 1))
        r.start(p.z + zs[k])
        out.append(r)
    return out


def draw_standings(t, w, rows, me="YOU"):
    """Little leaderboard in the top-right corner: [(name, value text)] already sorted."""
    for i, (name, val) in enumerate(rows):
        mine = name == me
        t.draw("%d  %s   %s" % (i + 1, name, val), w - 16, 14 + i * 26, 22, (255, 225, 90) if mine else (225, 225, 225), "r")


def daily_text(g):
    d = getattr(g, "daily", None)
    return ("DAILY CHALLENGE:  " + d["text"]) if d else ""


class HillRaceMode(TerrainMode):
    """Gate race against three computer drivers. Every gate adds time for whoever takes it."""
    key = "hillrace"
    title = "GATE RACE"
    GAP = 320.0

    def gate(self, i):
        z = self.start_z + i * self.GAP
        return t_cx(z), z

    def setup(self):
        g, p = self.g, self.g.player
        self.traffic = TerrainTraffic(g.world, g.rnd, p, 6, 4)
        self.start_z = self.maxz = p.z
        self.over = self.near = self.pots = self.km = 0
        self.extra, self.top, self.alt = 0.0, 0.0, 0.0
        self.used = set()
        self.gi = 1
        self.reached = 0
        self.bank = self.GAP / 17.0 + 16.0
        self.pen_cd = 0.0
        self.rivals = make_rivals(g, p, (19.0, 17.0, 20.5))

    def draw_cars(self):
        return self.traffic.cars + self.rivals

    def hit_cars(self):
        return self.traffic.cars + self.rivals

    def standings(self):
        rows = [("YOU", self.reached, self.g.player.z)] + [(r.name, r.gates, r.z) for r in self.rivals]
        rows.sort(key=lambda e: (-e[1], -e[2]))
        return rows

    def end(self, title):
        place = 1 + sum(1 for r in self.rivals if r.gates > self.reached)
        stars, ln = self.g.road_result(1, self.reached)
        lines = [title, "Gates  %d     Place  %s" % (self.reached, _ordinal(place - 1))]
        lines += ["%s  %d gates" % (r.name, r.gates) for r in self.rivals] + ln
        self.finish(True, "YOU WON THE RACE!" if place == 1 else "%s PLACE" % _ordinal(place - 1).upper(), lines, stars=stars,
                    extra=dict(score=self.reached * 100, best_key="hillrace_best", reward=self.reached * 8 + (40 if place == 1 else 0),
                               road_stars=True))

    def run(self, dt):
        g, p = self.g, self.g.player
        self.bank -= dt
        self.pen_cd = max(0.0, self.pen_cd - dt)
        self.maxz = max(self.maxz, p.z)
        self.potholes(abs(p.vf) * 3.6)
        road_wear(p, abs(p.vf) * 3.6, dt)
        for r in self.rivals:
            r.update(dt, self.traffic.cars, p.z)
        gx, gz = self.gate(self.gi)
        for r in self.rivals:                                          # a rival got there first
            if r.z >= gz:
                r.gates += 1
                self.popup("%s TOOK GATE %d" % (r.name, self.gi), (255, 150, 120), 34)
                self.gi += 1
                break
        gx, gz = self.gate(self.gi)
        if math.hypot(p.x - gx, p.z - gz) < 9.5:
            self.reached += 1
            self.gi += 1
            add = self.GAP / 17.0 + 4.0
            self.bank += add
            g.audio.play("ding")
            g.particles.burst(gx, g.world.height(gx, gz) + 2.0, gz, (1.0, 0.85, 0.2), 30, 9.0)
            self.do_flash((1.0, 0.9, 0.4), 0.3)
            self.popup("GATE %d  +%d s" % (self.reached, add), (255, 225, 120), 44)
        if p.impact > 9.0 and p.last_hit == "car" and self.pen_cd <= 0.0:
            self.pen_cd = 1.5
            self.bank -= 3.0
            self.popup("CRASH  -3 s", (255, 110, 90), 40)
        if p.damage >= 1.0:
            self.end("CAR WRECKED")
        elif self.bank <= 0.0:
            self.bank = 0.0
            self.end("TIME UP")

    def marks(self):
        return [self.gate(self.gi) + ((1.0, 0.85, 0.15),)] + [(r.x, r.z, (1.0, 0.3, 0.3)) for r in self.rivals]

    def draw3d(self, eye):
        w = self.g.world
        for i, (sz, col) in enumerate(((1.0, (1.0, 0.85, 0.15)), (0.6, (0.6, 0.7, 0.8)))):
            gx, gz = self.gate(self.gi + i)
            draw_t_gate(w, gx, gz, self.t, col, sz)

    def hud(self, w, h):
        p = self.g.player
        if self.phase == "count":
            self.g.text.draw(daily_text(self.g) or "Take the gates before the rivals do!", w / 2, h * 0.5, 28, (255, 255, 255), "c")
            return
        rows = self.standings()
        place = [r[0] for r in rows].index("YOU") + 1
        self.hud_center_time(w, self.bank, "GATE %d      PLACE %d / %d" % (self.reached + 1, place, len(rows)))
        draw_standings(self.g.text, w, [(n, "%d" % gt) for n, gt, _ in rows])
        gx, gz = self.gate(self.gi)
        _gate_arrow(w, p, gx, gz)
        self.g.text.draw("%d m" % math.hypot(gx - p.x, gz - p.z), w / 2, 186, 28, (255, 255, 255), "c")
        self.warn(w, h)


class HillClimbMode(TerrainMode):
    """Time attack to the 3 km goal against three rivals and your own best-time ghost."""
    key = "hillclimb"
    title = "TIME ATTACK"
    GOAL = 3000.0
    LIMIT = 210.0

    def setup(self):
        g, p = self.g, self.g.player
        self.traffic = TerrainTraffic(g.world, g.rnd, p, 4, 3)
        self.start_z = self.maxz = p.z
        self.over = self.near = self.pots = self.km = 0
        self.extra, self.top, self.alt = 0.0, 0.0, 0.0
        self.used = set()
        self.run_t = 0.0
        self.pen_cd = 0.0
        self.rivals = make_rivals(g, p, (23.0, 21.0, 25.0))
        saved = g.save["road"]["ghosts"].get(g.scenery)
        self.ghost = GhostCar(g.world, saved["mi"], saved["path"]) if saved else None
        self.ghost_time = saved["t"] if saved else None
        self.rec, self.rec_t = [], 0.0

    def draw_cars(self):
        return self.traffic.cars + self.rivals + ([self.ghost] if self.ghost and self.ghost.visible else [])

    def hit_cars(self):
        return self.traffic.cars + self.rivals

    def standings(self):
        rows = [("YOU", self.g.player.z)] + [(r.name, r.z) for r in self.rivals]
        rows.sort(key=lambda e: -e[1])
        return rows

    def run(self, dt):
        g, p = self.g, self.g.player
        self.run_t += dt
        self.pen_cd = max(0.0, self.pen_cd - dt)
        self.maxz = max(self.maxz, p.z)
        self.top = max(self.top, abs(p.vf) * 3.6)
        self.potholes(abs(p.vf) * 3.6)
        road_wear(p, abs(p.vf) * 3.6, dt)
        goal = self.start_z + self.GOAL
        for r in self.rivals:
            r.update(dt, self.traffic.cars, p.z)
            if r.finish_t is None and r.z >= goal:
                r.finish_t = self.run_t
                self.popup("%s FINISHED  %.1f s" % (r.name, r.finish_t), (255, 150, 120), 34)
        if self.ghost:
            self.ghost.at(self.run_t)
        self.rec_t += dt
        if self.rec_t >= 0.5:                                      # record this run so it can become the next ghost
            self.rec_t -= 0.5
            self.rec.append([round(p.x, 1), round(p.z, 1), round(p.h, 2)])
        dist = self.maxz - self.start_z
        if p.impact > 9.0 and p.last_hit == "car" and self.pen_cd <= 0.0:
            self.pen_cd = 1.5
            self.run_t += 3.0
            self.popup("CRASH  +3 s", (255, 110, 90), 40)
        lines = ["Time  %.1f s" % self.run_t, "Top speed  %d km/h" % int(self.top), "Potholes hit  %d" % self.pots]
        if dist >= self.GOAL:
            place = 1 + sum(1 for r in self.rivals if r.finish_t is not None)
            stars, ln = g.road_result(2, self.run_t)
            if g.save_ghost(self.run_t, self.rec, p.mi):
                ln.append("NEW BEST TIME - ghost saved!")
            elif self.ghost_time:
                ln.append("Best ghost  %.1f s" % self.ghost_time)
            sc = int((self.LIMIT - self.run_t) * 20) + 200 + (4 - place) * 100
            self.finish(True, "YOU WON THE RACE!" if place == 1 else "%s PLACE" % _ordinal(place - 1).upper(),
                        lines + ["Place  %s" % _ordinal(place - 1), "Score  %d" % sc] + ln, stars=stars,
                        extra=dict(score=sc, best_key="hillclimb_best", reward=int(60 + (self.LIMIT - self.run_t) * 0.5) + (50 if place == 1 else 0),
                                   road_stars=True))
        elif p.damage >= 1.0:
            self.finish(False, "CAR WRECKED", ["Distance  %d / %d m" % (dist, self.GOAL)])
        elif self.run_t >= self.LIMIT:
            self.finish(False, "TIME UP", ["Distance  %d / %d m" % (dist, self.GOAL)])

    def marks(self):
        z = self.start_z + self.GOAL
        return [(t_cx(z), z, (0.3, 1.0, 0.4))] + [(r.x, r.z, (1.0, 0.3, 0.3)) for r in self.rivals]

    def draw3d(self, eye):
        z = self.start_z + self.GOAL
        draw_t_gate(self.g.world, t_cx(z), z, self.t, (0.3, 1.0, 0.4), 1.3)

    def hud(self, w, h):
        g, p = self.g, self.g.player
        if self.phase == "count":
            msg = daily_text(g) or ("Beat the rivals%s to the goal!" % (" and your ghost" if self.ghost else ""))
            g.text.draw(msg, w / 2, h * 0.5, 28, (255, 255, 255), "c")
            return
        dist = self.maxz - self.start_z
        rows = self.standings()
        place = [r[0] for r in rows].index("YOU") + 1
        self.hud_center_time(w, max(0.0, self.LIMIT - self.run_t), "GOAL  %d / %d m      PLACE %d / %d" % (dist, self.GOAL, place, len(rows)), 20.0)
        bw = 420
        rect2d(w / 2 - bw / 2, 118, bw, 12, (0, 0, 0, 0.5))
        rect2d(w / 2 - bw / 2, 118, bw * clamp(dist / self.GOAL, 0, 1), 12, (0.3, 1.0, 0.45, 1.0))
        for r in self.rivals:
            rect2d(w / 2 - bw / 2 + bw * clamp((r.z - self.start_z) / self.GOAL, 0, 1) - 3, 114, 6, 20, (1.0, 0.3, 0.3, 1.0))
        draw_standings(g.text, w, [(n, "%d m" % max(0, z - self.start_z)) for n, z in rows])
        if self.ghost and self.ghost.visible:
            gap = (self.ghost.z - p.z)
            g.text.draw("GHOST  %d m %s" % (abs(gap), "AHEAD" if gap > 0 else "BEHIND"), w / 2, 150, 24,
                        (120, 200, 255) if gap <= 0 else (255, 170, 120), "c")
        self.warn(w, h)


class MPRoadTripMode(MPMode):
    """Road trip for 2-4 players (split screen): endless drive, gate race or 3 km time attack."""
    key = "terrain"
    world_key = "terrain"
    no_plane = True
    GAP = 320.0
    GOAL = 3000.0
    LIMIT = 210.0

    def __init__(self, g, style=0):
        MPMode.__init__(self, g)
        self.style = style
        self.title = ("ROAD TRIP", "GATE RACE", "TIME ATTACK")[style]

    def setup(self):
        g, n = self.g, self.n
        self.maxz = [g.pool[i].z for i in range(n)]
        self.extra, self.over, self.near, self.pots = [0.0] * n, [0] * n, [0] * n, [0] * n
        self.used = [set() for _ in range(n)]
        for i in range(n):
            self.traffics[i] = TerrainTraffic(g.world, g.rnd, g.pool[i], 8 if self.style != 2 else 4, 6 if self.style != 2 else 3)
        self.gi, self.reached = 1, [0] * n
        self.bank = self.GAP / 17.0 + 18.0
        self.fin, self.first_t, self.run_t = [None] * n, None, 0.0

    def pscore(self, i):
        return int(max(0.0, self.maxz[i]) / 10.0 + self.extra[i])

    def gate(self, k):
        z = k * self.GAP
        return t_cx(z), z

    def pothole(self, i, p, kmh):
        g = self.g
        for key, px, pz, r in g.world.potholes_near(p.x, p.z):
            if key not in self.used[i] and math.hypot(p.x - px, p.z - pz) < r + 0.9 and kmh > 15:
                self.used[i].add(key)
                self.pots[i] += 1
                p.vx *= 0.8
                p.vz *= 0.8
                p.y += 0.3
                if kmh > 45.0:                                    # slower than 45 km/h: a jolt, but no damage
                    p.damage = min(1.0, p.damage + min(0.03, 0.004 + (kmh - 45.0) * 0.0004))
                g.cam_pool[i].shake = max(g.cam_pool[i].shake, 0.5)
                g.audio.play("crash_light", 0.3)
                self.mpopup(i, "POTHOLE!", (255, 160, 90), 32)

    def run(self, dt):
        g, n = self.g, self.n
        self.run_t += dt
        if self.style == 1:
            self.bank -= dt
        for i in range(n):
            p = g.pool[i]
            if p.out:
                continue
            self.maxz[i] = max(self.maxz[i], p.z)
            kmh = abs(p.vf) * 3.6
            self.pothole(i, p, kmh)
            road_wear(p, kmh, dt)
            for c in self.traffics[i].cars:
                dz = c.z - p.z
                if c.last_dz is not None and not c.scored and c.last_dz * dz <= 0 and abs(dz) < 40:
                    lat = abs(c.x - p.x)
                    if c.oncoming and lat < 6.0 and kmh > 40 and p.last_hit is None:
                        c.scored = True
                        self.near[i] += 1
                        self.extra[i] += 50
                        self.mpopup(i, "NEAR MISS  +50", (255, 235, 90), 34)
                    elif (not c.oncoming) and c.last_dz > 0 and lat < 6.0 and kmh > 30:
                        c.scored = True
                        self.over[i] += 1
                        self.extra[i] += 100
                        self.mpopup(i, "OVERTAKE  +100", (120, 230, 255), 34)
                c.last_dz = dz
            if p.damage >= 1.0:
                g.do_crash_fx(p)
                self.knock_out(i, "WRECKED!")
                continue
            if self.style == 1:
                gx, gz = self.gate(self.gi)
                if math.hypot(p.x - gx, p.z - gz) < 9.5:
                    self.reached[i] += 1
                    add = self.GAP / 17.0 + 4.0
                    self.bank += add
                    g.audio.play("ding")
                    for j in range(n):
                        self.mpopup(j, ("GATE %d  +%d s" % (self.reached[i], add)) if j == i else ("PLAYER %d TOOK THE GATE" % (i + 1)),
                                    (255, 225, 120) if j == i else (255, 200, 120), 34)
                    self.gi += 1
            elif self.style == 2 and self.fin[i] is None and p.z >= self.GOAL:
                self.fin[i] = self.run_t
                p.autobrake = True
                if self.first_t is None:
                    self.first_t = self.run_t
                    g.audio.play("ding")
                self.mpopup(i, "GOAL!  %.1f s" % self.fin[i], (255, 225, 120), 44)
        alive = self.alive()
        if self.style == 0 and not alive:
            lines, order = self.ranking_lines([self.pscore(i) for i in range(n)],
                                              lambda i: "%d pts   %.2f km" % (self.pscore(i), max(0.0, self.maxz[i]) / 1000.0))
            self.finish(True, "PLAYER %d WINS!" % (order[0] + 1), lines)
        elif self.style == 1 and (self.bank <= 0.0 or not alive):
            self.bank = max(0.0, self.bank)
            lines, order = self.ranking_lines([self.reached[i] * 100 for i in range(n)], lambda i: "%d gates" % self.reached[i])
            self.finish(True, "PLAYER %d WINS!" % (order[0] + 1), lines)
        elif self.style == 2:
            done = all(self.fin[i] is not None or g.pool[i].out for i in range(n))
            if done or self.run_t >= self.LIMIT or (self.first_t is not None and self.run_t - self.first_t > 10.0):
                order = sorted(range(n), key=lambda i: (0, self.fin[i]) if self.fin[i] is not None else (1, -self.maxz[i]))
                lines = []
                for k, i in enumerate(order):
                    if self.fin[i] is not None:
                        lines.append("%s   Player %d   %.1f s" % (_ordinal(k), i + 1, self.fin[i]))
                    else:
                        lines.append("%s   Player %d   %d / %d m" % (_ordinal(k), i + 1, max(0, self.maxz[i]), self.GOAL))
                self.finish(True, "PLAYER %d WINS!" % (order[0] + 1) if self.fin[order[0]] is not None else "TIME UP", lines)

    def marks(self):
        if self.style == 1:
            return [self.gate(self.gi) + ((1.0, 0.85, 0.15),)]
        if self.style == 2:
            return [(t_cx(self.GOAL), self.GOAL, (0.3, 1.0, 0.4))]
        return []

    def draw3d(self, eye):
        w = self.g.world
        if self.style == 1:
            for k, (sz, col) in enumerate(((1.0, (1.0, 0.85, 0.15)), (0.6, (0.6, 0.7, 0.8)))):
                gx, gz = self.gate(self.gi + k)
                draw_t_gate(w, gx, gz, self.t, col, sz)
        elif self.style == 2:
            draw_t_gate(w, t_cx(self.GOAL), self.GOAL, self.t, (0.3, 1.0, 0.4), 1.3)

    def board(self):
        if self.style == 0:
            return [(i, "%d" % self.pscore(i), self.g.pool[i].out) for i in range(self.n)]
        if self.style == 1:
            return [(i, "%d" % (self.reached[i] * 100), self.g.pool[i].out) for i in range(self.n)]
        return [(i, ("%.1f s" % self.fin[i]) if self.fin[i] is not None else "%d%%" % clamp(100 * self.maxz[i] / self.GOAL, 0, 100),
                 self.g.pool[i].out) for i in range(self.n)]

    def hud(self, w, h):
        g, t, i = self.g, self.g.text, self.g.pi
        if self.phase == "count":
            return
        if self.style == 0:
            t.draw("%d" % self.pscore(i), w / 2, 8, 64, (255, 255, 255), "c")
            t.draw("%.2f km    OVERTAKES %d" % (max(0.0, self.maxz[i]) / 1000.0, self.over[i]), w / 2, 72, 22, (255, 215, 90), "c")
        elif self.style == 1:
            self.hud_center_time(w, self.bank, "YOUR GATES %d" % self.reached[i])
            gx, gz = self.gate(self.gi)
            self.hud_arrow(w, (gx, gz), (1.0, 0.85, 0.15))
            t.draw("%d m" % math.hypot(gx - g.player.x, gz - g.player.z), w / 2, 186, 24, (255, 255, 255), "c")
        else:
            self.hud_center_time(w, max(0.0, self.LIMIT - self.run_t), "GOAL  %d / %d m" % (max(0, self.maxz[i]), self.GOAL), 20.0)
            bw = min(420.0, w * 0.8)
            rect2d(w / 2 - bw / 2, 118, bw, 10, (0, 0, 0, 0.5))
            for j in range(self.n):
                c = MP_COLS[j]
                rect2d(w / 2 - bw / 2 + bw * clamp(self.maxz[j] / self.GOAL, 0, 1) - 4, 114, 8, 18, (c[0], c[1], c[2], 1))
        TerrainMode.warn(self, w, h)


# =============================================================================
#  MONSTER RAMPAGE  -  drive a monster truck over cars, bikes and trucks
# =============================================================================
MONSTER_IDS = [i for i, v in enumerate(VEHICLES) if v.get("kind") == "monster"]
CRUSH_POINTS = {"car": 100, "bike": 60, "truck": 200}


def crush_points(ai, combo):
    try:
        base = CRUSH_POINTS[VEHICLES[ai.mi]["cat"]]
    except (IndexError, KeyError, AttributeError):
        base = 100
    return int(base * (1.0 + 0.5 * min(combo, 6)))


class MonsterMode(Mode):
    """Monster truck rampage: crush as many vehicles as you can before the clock runs out."""
    key = "monster"
    world_key = "terrain"
    title = "MONSTER RAMPAGE"
    monster_only = True
    rkey = "monster"
    best_key = "monster_best"
    over_title = "RAMPAGE OVER"

    def setup(self):
        g, p = self.g, self.g.player
        self.traffic = TerrainTraffic(g.world, g.rnd, p, 14, 10)
        self.bank, self.score, self.crushed, self.combo, self.combo_t, self.best = 75.0, 0, 0, 0, 0.0, 0

    def run(self, dt):
        g, p = self.g, self.g.player
        self.bank -= dt
        self.combo_t -= dt
        if self.combo_t <= 0.0:
            self.combo = 0
        for ai in p.crushed:
            pts = crush_points(ai, self.combo)
            self.combo += 1
            self.best = max(self.best, self.combo)
            self.combo_t = 3.0
            self.score += pts
            self.crushed += 1
            self.bank += 2.0
            g.audio.play("crash_light", 0.8)
            g.particles.burst(ai.x, getattr(ai, "y", 0.0) + 0.6, ai.z, (1.0, 0.7, 0.2), 22, 8.0)
            self.do_flash((1.0, 0.8, 0.3), 0.18)
            self.popup("CRUSHED!  +%d" % pts if self.combo < 2 else "CRUSHED x%d  +%d" % (self.combo, pts), (255, 200, 80), 44)
        p.crushed.clear()
        if self.bank <= 0.0:
            self.bank = 0.0
            stars, ln = self.g.road_result(self.rkey, self.score)
            extra_lines = ["Longest air  %.1f s   Flips  %d" % (self.best_air, self.flips)] if self.rkey == "stunts" else []
            self.finish(True, self.over_title, ["Vehicles crushed  %d" % self.crushed, "Best combo  x%d" % self.best] + extra_lines
                        + ["Score  %d" % self.score] + ln, stars=stars,
                        extra=dict(score=self.score, best_key=self.best_key, reward=min(200, 6 * self.crushed + self.score // 100), road_stars=True))

    def hud(self, w, h):
        if self.phase == "count":
            self.g.text.draw("Drive OVER the traffic - the bigger the vehicle, the more points!", w / 2, h * 0.5, 30, (255, 255, 255), "c")
            return
        self.hud_center_time(w, self.bank, "SCORE %d      CRUSHED %d" % (self.score, self.crushed), 10.0)
        if self.combo > 1:
            self.g.text.draw("COMBO x%d" % self.combo, w / 2, 118, 40 + 4 * min(self.combo, 6), (255, 200, 60), "c")


class MPMonsterMode(MPMode):
    """Monster rampage for 2-4 players: everybody crushes their own traffic, the highest score wins."""
    key = "monster"
    world_key = "terrain"
    title = "MONSTER RAMPAGE"
    monster_only = True

    def setup(self):
        g, n = self.g, self.n
        for i in range(n):
            self.traffics[i] = TerrainTraffic(g.world, g.rnd, g.pool[i], 14, 10)
        self.bank = 75.0
        self.score, self.crushed, self.combo, self.combo_t = [0] * n, [0] * n, [0] * n, [0.0] * n

    def run(self, dt):
        g, n = self.g, self.n
        self.bank -= dt
        for i in range(n):
            p = g.pool[i]
            self.combo_t[i] -= dt
            if self.combo_t[i] <= 0.0:
                self.combo[i] = 0
            for ai in p.crushed:
                pts = crush_points(ai, self.combo[i])
                self.combo[i] += 1
                self.combo_t[i] = 3.0
                self.score[i] += pts
                self.crushed[i] += 1
                g.audio.play("crash_light", 0.6)
                g.particles.burst(ai.x, getattr(ai, "y", 0.0) + 0.6, ai.z, (1.0, 0.7, 0.2), 18, 8.0)
                self.mpopup(i, "CRUSHED!  +%d" % pts, (255, 200, 80), 38)
            p.crushed.clear()
        if self.bank <= 0.0:
            self.bank = 0.0
            lines, order = self.ranking_lines(self.score, lambda i: "%d pts   %d crushed" % (self.score[i], self.crushed[i]))
            self.finish(True, "PLAYER %d WINS!" % (order[0] + 1), lines)

    def board(self):
        return [(i, "%d" % self.score[i], False) for i in range(self.n)]

    def hud(self, w, h):
        i = self.g.pi
        if self.phase == "count":
            return
        self.hud_center_time(w, self.bank, "YOUR SCORE %d      CRUSHED %d" % (self.score[i], self.crushed[i]), 10.0)
        if self.combo[i] > 1:
            self.g.text.draw("COMBO x%d" % self.combo[i], w / 2, 118, 34, (255, 200, 60), "c")


def trick_points(ev, combo):
    base = int(ev["t"] * 60) + ev["flips"] * 300 + ev["rolls"] * 250 + ev["spins"] * 150 + int(ev["height"]) * 10
    names = []
    if ev["flips"]:
        names.append(("FRONTFLIP" if ev["pdir"] > 0 else "BACKFLIP") + (" x%d" % ev["flips"] if ev["flips"] > 1 else ""))
    if ev["rolls"]:
        names.append("BARREL ROLL" + (" x%d" % ev["rolls"] if ev["rolls"] > 1 else ""))
    if ev["spins"]:
        names.append("360 SPIN" if ev["spins"] == 1 else "%d SPINS" % ev["spins"])
    pts = base * (1.5 if ev["clean"] else 0.3) * (1.0 + 0.5 * min(combo, 6))
    return int(pts), (" + ".join(names) or "BIG AIR")


class StuntMode(MonsterMode):
    """Monster freestyle: hit the ramps, fly, flip and crush traffic. Air time, flips, rolls and spins score."""
    key = "stunts"
    title = "MONSTER STUNTS"
    ramps = True
    rkey = "stunts"
    best_key = "stunts_best"
    over_title = "SHOW OVER"

    def setup(self):
        g, p = self.g, self.g.player
        self.traffic = TerrainTraffic(g.world, g.rnd, p, 9, 6)
        self.bank, self.score, self.crushed, self.combo, self.combo_t, self.best = 75.0, 0, 0, 0, 0.0, 0
        self.flips = self.best_air = 0
        self.best_air = 0.0

    def tricks(self):
        g, p = self.g, self.g.player
        for ev in p.stunt_events:
            if ev["t"] < 0.35:
                continue
            pts, name = trick_points(ev, self.combo)
            self.best_air = max(self.best_air, ev["t"])
            self.flips += ev["flips"]
            if ev["clean"]:
                self.combo += 1
                self.best = max(self.best, self.combo)
                if ev["flips"] or ev["rolls"]:
                    self.bank += 3.0
                self.popup("%s  +%d" % (name, pts), (255, 215, 80), 42)
            else:
                self.combo = 0
                self.popup("SKETCHY LANDING  +%d" % pts, (255, 130, 90), 38)
            self.combo_t = 3.5
            self.score += pts
            g.cam.shake = max(g.cam.shake, 0.5)
            g.audio.play("crash_light", 0.5)
        p.stunt_events.clear()

    def run(self, dt):
        self.tricks()
        MonsterMode.run(self, dt)

    def hud(self, w, h):
        p, t = self.g.player, self.g.text
        if self.phase == "count":
            t.draw("Hit the ramps!  In the air: S = backflip,  SPACE = frontflip,  SHIFT + A / D = barrel roll.  Land on your wheels!", w / 2, h * 0.5, 26, (255, 255, 255), "c")
            return
        MonsterMode.hud(self, w, h)
        if p.air:
            t.draw("AIR  %.1f s" % p.air_t, w / 2, 150, 54, (255, 255, 255), "c")
            t.draw("FLIPS %d    ROLLS %d    SPINS %d" % (int((abs(p.air_pitch) + 70) // 360), int((abs(p.air_roll) + 70) // 360),
                                                         int((abs(math.degrees(p.air_yaw)) + 70) // 360)), w / 2, 210, 26, (255, 215, 90), "c")


class MPStuntMode(MPMonsterMode):
    key = "stunts"
    title = "MONSTER STUNTS"
    ramps = True

    def setup(self):
        MPMonsterMode.setup(self)
        n = self.n
        for i in range(n):
            self.traffics[i] = TerrainTraffic(self.g.world, self.g.rnd, self.g.pool[i], 9, 6)

    def run(self, dt):
        g = self.g
        for i in range(self.n):
            p = g.pool[i]
            for ev in p.stunt_events:
                if ev["t"] < 0.35:
                    continue
                pts, name = trick_points(ev, self.combo[i])
                self.combo[i] = self.combo[i] + 1 if ev["clean"] else 0
                self.combo_t[i] = 3.5
                self.score[i] += pts
                g.audio.play("crash_light", 0.4)
                self.mpopup(i, ("%s  +%d" if ev["clean"] else "SKETCHY  %s  +%d") % (name, pts) if ev["clean"] else "SKETCHY LANDING  +%d" % pts,
                            (255, 215, 80), 34)
            p.stunt_events.clear()
        MPMonsterMode.run(self, dt)

    def hud(self, w, h):
        MPMonsterMode.hud(self, w, h)
        p, t = self.g.player, self.g.text
        if p.air:
            t.draw("AIR  %.1f s" % p.air_t, w / 2, 150, 40, (255, 255, 255), "c")


# =============================================================================
#  STORY MODE: 50 LEVELS, EASY -> HARD
# =============================================================================
LEVEL_TYPES = ["race", "traffic", "drag", "coins", "drift"]
LEVEL_NAMES = {"race": "Checkpoint Rush", "traffic": "Highway Run", "drag": "Drag Duel",
               "coins": "Coin Rush", "drift": "Drift King"}


def make_level(L):
    d = (L - 1) / 49.0
    boss = (L % 10 == 0)
    if boss:
        d = min(1.0, d + 0.06)
    t = LEVEL_TYPES[(L - 1) % 5]
    if t == "race":
        P = dict(cps=3 + int(d * 7) + (2 if boss else 0), vref=lerp(11.0, 24.0, d),
                 traffic=int(lerp(6, 34, d)), penalty=lerp(2.0, 4.0, d))
        desc = "Hit %d checkpoints before the clock runs out. Crashing costs time." % P["cps"]
    elif t == "traffic":
        goal = lerp(1500.0, 6500.0, d)
        P = dict(goal=goal, limit=goal / lerp(19.0, 40.0, d) + 12.0, density=lerp(0.5, 1.4, d),
                 oncoming=d > 0.2, changes=d > 0.45)
        desc = "Drive %.1f km on the highway in %d s. One crash and it's over." % (goal / 1000.0, int(P["limit"]))
    elif t == "drag":
        P = dict(rating=lerp(0.78, 1.06, d) + (0.03 if boss else 0.0), reaction=lerp(0.45, 0.12, d),
                 shift_delay=lerp(0.40, 0.16, d))
        desc = "Beat the rival over 400 m. Launch control + clean shifts win races."
    elif t == "coins":
        n = int(lerp(10, 40, d))
        P = dict(n=n, radius=lerp(160.0, 420.0, d), time=n * lerp(5.5, 3.2, d) + 20, traffic=int(lerp(8, 30, d)))
        desc = "Collect %d coins scattered around the city in %d s." % (n, int(P["time"]))
    else:
        P = dict(target=int(lerp(2500, 45000, d)), time=lerp(60.0, 90.0, d), traffic=int(lerp(0, 8, d)))
        desc = "Score %d drift points in %d s. Use SPACE + steering, keep the chain alive." % (P["target"], int(P["time"]))
    return dict(n=L, type=t, d=d, boss=boss, P=P, desc=desc,
                name=("BOSS: " if boss else "") + LEVEL_NAMES[t])


LEVELS = [make_level(i) for i in range(1, 51)]


def build_story_mode(g, lv):
    t, P = lv["type"], lv["P"]
    if t == "race":
        return CheckpointMode(g, lv, P)
    if t == "traffic":
        return TrafficRunMode(g, lv, P)
    if t == "drag":
        return DragMode(g, lv, P)
    if t == "coins":
        return CoinRushMode(g, lv, P)
    return DriftMode(g, lv, P)


# =============================================================================
#  SAVE FILE
# =============================================================================
def load_save():
    data = {"stars": {}, "best": {}, "coins": 0, "mute": False, "car": 0, "color": 0}
    try:
        with open(SAVE_PATH) as f:
            data.update(json.load(f))
    except Exception:
        pass
    return data


def write_save(data):
    try:
        with open(SAVE_PATH, "w") as f:
            json.dump(data, f)
    except Exception:
        pass


def star2d(cx, cy, r, color):
    glColor4f(*color)
    glBegin(GL_TRIANGLE_FAN)
    glVertex2f(cx, cy)
    for i in range(11):
        a = -math.pi / 2 + i * math.pi / 5
        rr = r if i % 2 == 0 else r * 0.45
        glVertex2f(cx + math.cos(a) * rr, cy + math.sin(a) * rr)
    glEnd()


def draw_clouds(eye, t):
    glDisable(GL_LIGHTING)
    glDisable(GL_FOG)
    glDepthMask(GL_FALSE)
    cb = (0.20 + 0.80 * daylight()) * (1.0 - 0.45 * ENV["rain"])
    glColor3f(0.97 * cb, 0.98 * cb, 1.0 * cb)
    glPushMatrix()
    glTranslatef(eye[0], 0, eye[2])
    glRotatef(t * 0.5, 0, 1, 0)
    glCallList(LISTS["clouds"])
    glPopMatrix()
    glDepthMask(GL_TRUE)
    glEnable(GL_LIGHTING)
    glEnable(GL_FOG)


MENU_ITEMS = [
    ("PLAYERS", "players", "Choose 1, 2 or 3 players on one screen. Each player picks a vehicle first."),
    ("STORY MODE", "story", "50 levels from easy to hard: races, highway runs, drag duels, coin rushes and drifting."),
    ("TRAFFIC RACING", "traffic", "Endless highway. Weave through traffic, near-misses and oncoming lanes give big combos."),
    ("CITY MODE", "city", "Checkpoint challenge across the city against the clock. Every checkpoint adds time."),
    ("DRAG RACE", "drag", "400 m strip. Perfect launch, perfect shifts, beat the rival. Win streaks make him faster."),
    ("SKY RINGS", "rings", "Fly a plane through glowing rings over the city. Each ring adds time. Keep the combo going!"),
    ("POLICE CHASE", "police", "Cops are after you! Survive 100 seconds. Ram them to take them down. Don't stop, don't wreck."),
    ("DELIVERY", "delivery", "Pick up packages and deliver them before time runs out. Crashes damage the cargo and cut your pay."),
    ("ROAD TRIP", "terrain", "18 landscapes (mountain, snow, desert, canyon, dunes, marsh, glacier, city...): endless drive, gate race or time attack."),
    ("MONSTER RAMPAGE", "monster", "Drive a monster truck right over cars, bikes and trucks. Crush as many as you can before time runs out!"),
    ("MONSTER STUNTS", "stunts", "Monster truck freestyle: hit the ramps, fly, flip and crush traffic. Air time and tricks score!"),
    ("DAILY CHALLENGE", "daily", "A new road-trip challenge every day: fixed landscape, weather and goal. Win coins and build a streak!"),
    ("OPEN WORLD", "open", "A huge free-roam city with traffic and 160 coins to find. No rules, just drive."),
    ("GARAGE", "garage", "28 vehicles: 7 cars, 7 bikes, 7 trucks, 7 airplanes. Pick one, then drive or fly it!"),
    ("SETTINGS", "settings", "Volume, weather, time of day, speed lines, minimap, police difficulty and split-screen direction."),
    ("STATS", "stats", "Your driving record: distance, time, wins, top speed and more."),
    ("SOUND", "sound", "Turn all sound on or off.  (M works anywhere in the game)"),
    ("QUIT", "quit", "Save and exit."),
]
TYPE_COLORS = {"race": (0.25, 0.55, 1.0), "traffic": (1.0, 0.55, 0.15), "drag": (1.0, 0.25, 0.25),
               "coins": (1.0, 0.85, 0.2), "drift": (0.7, 0.4, 1.0)}


class Game:
    def __init__(self):
        pygame.mixer.pre_init(SR, -16, 2, 512)
        pygame.init()
        pygame.display.set_caption("CITY DRIVE 3D")
        self.create_window()
        init_gl()
        self.text = TextRenderer()
        self.clock = pygame.time.Clock()
        self.save = load_save()
        self.init_progress()
        self.set_sel = 0
        self.rnd = random.Random()
        self.audio = Audio()
        self.audio.progress = self.splash

        self.splash("Loading ...")
        build_textures()
        build_shared_lists()
        self.audio.setup(self.splash)
        self.audio.muted = bool(self.save.get("mute"))
        self.audio.master = 0.095 * SETTINGS["vol"]
        self.garage = GarageScene()
        self.player = PlayerCar()
        self.cam = ChaseCamera()
        self.particles = Particles()
        self.skids = SkidMarks()
        self.pool = [self.player, PlayerCar(), PlayerCar(), PlayerCar()]          # up to 4 local players
        self.cam_pool = [self.cam, ChaseCamera(), ChaseCamera(), ChaseCamera()]
        self.skid_list = [self.skids, SkidMarks(), SkidMarks(), SkidMarks()]
        self.vp_cell = None        # scissor box of the split-screen cell being drawn (GL window coords)
        self.vp_map = None         # (x, y, scale, virtual height) of that cell, for the minimap
        self._tmini = {}           # road-trip minimap: cached ground colours per player
        self.nplayers = 1          # chosen on the player-select screen
        self.np_run = 1            # players taking part in the round that is running
        self.pi = 0                # slot being updated / drawn right now
        self.pc_sel = 0
        self.pick_i = 0
        self.pl_sel = []
        self.pc_from_menu = False
        self.worlds = {}
        self.world = None
        self.mode = None
        self.traffic = None
        self.factory = None

        self.state = "menu"
        self.sel_mi = int(clamp(self.save.get("car", 0), 0, len(VEHICLES) - 1))
        self.sel_ci = int(clamp(self.save.get("color", VEHICLES[self.sel_mi]["color"]), 0, len(COLORS) - 1))
        self.cat_sel = dict((c["key"], CAT_INDEX[c["key"]][0]) for c in CATS)       # last vehicle used in each type
        for ck, vi in (self.save.get("cat_sel") or {}).items():
            if ck in self.cat_sel and isinstance(vi, int) and vi in CAT_INDEX[ck]:
                self.cat_sel[ck] = vi
        self.cat_sel[VEHICLES[self.sel_mi]["cat"]] = self.sel_mi
        self.g_cat = CAT_KEYS.index(VEHICLES[self.sel_mi]["cat"])
        self.g_stage = "cat"
        self.g_spin = self.g_prop = self.g_aux = 0.0
        self.garage_yaw = 0.6
        self.garage_return = "menu"
        self.pop = 0.0
        self.g_rn = 0.0
        self.g_thr = 0.0
        self.blip = 0.0
        self.menu_sel = 0
        self.level_sel = 0
        self.res_sel = 0
        self.ui_t = 0.0
        self.paused = False
        self.show_help = True
        self.toast = ("", 0.0)
        self.t = 0.0
        self.mouse_prev = (0, 0)
        self.drag_streak = 0
        self.drag_manual = False
        self.result = None
        self.result_t = 0.0
        self.stars_played = 0
        self.confetti = []
        self.crash_cd = 0.0
        self.prev_boost = False
        self.running = True
        self.drift_on = False
        self.lights_mode = 0                  # Y: 0 auto (night), 1 on, 2 off
        self.daily = None
        rd = self.save.setdefault("road", {})
        for k_, v_ in (("stars", {}), ("unlocked", []), ("daily", {}), ("ghosts", {})):
            rd.setdefault(k_, v_)
        self.scenery = "mountain"
        self._act = ""
        self.pl_sel = [(self.sel_mi, self.sel_ci)]
        self.go("players")

    # ------------------------------------------------------------------ setup helpers
    def create_window(self):
        flags = pygame.DOUBLEBUF | pygame.OPENGL | pygame.RESIZABLE
        pygame.display.gl_set_attribute(pygame.GL_DEPTH_SIZE, 24)
        if MSAA:
            pygame.display.gl_set_attribute(pygame.GL_MULTISAMPLEBUFFERS, 1)
            pygame.display.gl_set_attribute(pygame.GL_MULTISAMPLESAMPLES, MSAA)
        try:
            pygame.display.set_mode((WIN_W, WIN_H), flags)
        except pygame.error:
            pygame.display.gl_set_attribute(pygame.GL_MULTISAMPLEBUFFERS, 0)
            pygame.display.gl_set_attribute(pygame.GL_MULTISAMPLESAMPLES, 0)
            pygame.display.set_mode((WIN_W, WIN_H), flags)

    def splash(self, msg):
        w, h = window_size()
        glViewport(0, 0, w, h)
        glClearColor(0.05, 0.07, 0.10, 1.0)
        glClear(GL_COLOR_BUFFER_BIT | GL_DEPTH_BUFFER_BIT)
        begin_2d(w, h)
        self.text.draw("CITY DRIVE 3D", w / 2, h / 2 - 80, 90, (255, 210, 60), "c")
        self.text.draw(msg, w / 2, h / 2 + 20, 34, (220, 220, 220), "c")
        self.text.draw(TIPS[(pygame.time.get_ticks() // 2500) % len(TIPS)], w / 2, h - 80, 26, (150, 170, 200), "c")
        end_2d()
        pygame.display.flip()
        pygame.event.pump()
        glClearColor(SKY_HORIZON[0], SKY_HORIZON[1], SKY_HORIZON[2], 1.0)

    def get_world(self, key):
        if key not in self.worlds:
            self.splash("Building the world ...")
            if key == "city":
                w = CityWorld(CITY_GRID, SEED)
                w.ensure_all()
            elif key == "open":
                w = CityWorld(OPEN_GRID, SEED + 7)
                x, z, _ = w.spawn_pose()
                w.ensure(x, z, 5)
            elif key == "terrain":
                w = TerrainWorld()
            elif key == "highway":
                w = StraightWorld("highway")
            else:
                w = StraightWorld("drag")
            self.worlds[key] = w
        return self.worlds[key]

    def say(self, msg):
        self.toast = (msg, 2.0)

    # ---- round 2: progress (owned vehicles, upgrades, stats) ----
    def init_progress(self):
        global UPG
        sv = self.save
        sv["coins"] = 2_000_000_000_000_000_000      # 20 lakh trillion coins (delete this line to play normally)
        if "owned" not in sv:
            own = {0, 7, 14, 21}
            if isinstance(sv.get("car"), int) and 0 <= sv["car"] < len(VEHICLES):
                own.add(sv["car"])
            for v in (sv.get("cat_sel") or {}).values():
                if isinstance(v, int) and 0 <= v < len(VEHICLES):
                    own.add(v)
            sv["owned"] = sorted(own)
            sv["coins"] = sv.get("coins", 0) + 200          # one-off welcome bonus for the new shop
        sv["owned"] = [i for i in sv["owned"] if isinstance(i, int) and 0 <= i < len(VEHICLES)]
        for k, v in (sv.get("settings") or {}).items():
            if k in SETTINGS and isinstance(v, int):
                SETTINGS[k] = v
        set_traffic_side(SETTINGS["side"])
        wm = (sv.get("settings") or {}).get("weather")
        if wm in WEATHER_MODES:
            ENV["mode"] = wm
        sv.setdefault("upg", {})
        UPG = sv["upg"]
        _TUNED.clear()
        st = sv.setdefault("stats", {})
        for k in ("dist", "time", "top", "wins", "races", "earned", "crashes", "air", "rings"):
            st.setdefault(k, 0)
        st.setdefault("cat_time", {})

    def is_owned(self, mi):
        return mi in self.save["owned"]

    def stat(self, key, add=0.0):
        st = self.save["stats"]
        st[key] = st.get(key, 0) + add
        return st[key]

    def garage_repair_check(self):
        if self.garage_return == "play" and self.player.damage > 0.02:
            self.player.damage = 0.0
            self.say("Car repaired!")


    # ---- local multiplayer: slots, player select, vehicle pick ----
    def set_slot(self, i):
        self.pi = i
        self.player = self.pool[i]
        self.cam = self.cam_pool[i]
        self.skids = self.skid_list[i]

    @property
    def players(self):
        return self.pool[:self.np_run]

    def choose_players(self, n):
        self.nplayers = n
        self.audio.play("ui_select")
        if n == 1:
            self.pl_sel = [(self.sel_mi, self.sel_ci)]
            self.menu_sel = 1
            self.go("menu")
            return
        self.pl_sel = [None] * n
        self.pick_i = 0
        self.mp_pick_next()

    def mp_default_pick(self):
        mi = self.cat_sel["car"] if VEHICLES[self.sel_mi]["cat"] == "plane" else self.sel_mi
        if mi not in self.save["owned"]:
            mi = 0
        self.sel_mi = mi
        self.sel_ci = VEHICLES[mi]["color"]

    def mp_pick_next(self):
        self.mp_default_pick()
        self.open_garage("mp")

    def mp_garage_done(self, back):
        if back:
            self.audio.play("ui_back")
            self.go("players")
            return
        self.pl_sel[self.pick_i] = (self.sel_mi, self.sel_ci)
        self.audio.play("ui_select")
        self.pick_i += 1
        if self.pick_i < self.nplayers:
            self.mp_pick_next()
            return
        self.sel_mi, self.sel_ci = self.pl_sel[0]
        self.commit_car()
        self.menu_sel = 1
        self.go("menu")

    def key_players(self, k):
        if k in (pygame.K_1, pygame.K_KP1):
            self.choose_players(1)
        elif k in (pygame.K_2, pygame.K_KP2):
            self.choose_players(2)
        elif k in (pygame.K_3, pygame.K_KP3):
            self.choose_players(3)
        elif k in (pygame.K_4, pygame.K_KP4):
            self.choose_players(4)
        elif k == pygame.K_v:
            SETTINGS["split"] ^= 1
            self.save["settings"] = dict(SETTINGS, weather=ENV["mode"])
            write_save(self.save)
            self.audio.play("ui_move", 0.7)
        elif k in (pygame.K_LEFT, pygame.K_a):
            self.pc_sel = max(0, self.pc_sel - 1)
            self.audio.play("ui_move", 0.6)
        elif k in (pygame.K_RIGHT, pygame.K_d):
            self.pc_sel = min(3, self.pc_sel + 1)
            self.audio.play("ui_move", 0.6)
        elif k in (pygame.K_RETURN, pygame.K_KP_ENTER, pygame.K_SPACE):
            self.choose_players(self.pc_sel + 1)
        elif k == pygame.K_ESCAPE:
            if self.pc_from_menu:
                self.audio.play("ui_back")
                self.go("menu")
            else:
                self.running = False

    def pc_rects(self, w, h):
        cw, gap = 262.0, 24.0
        x0 = w / 2 - (4 * cw + 3 * gap) / 2
        return [(x0 + i * (cw + gap), 160, cw, 220) for i in range(4)]

    def draw_players(self, w, h):
        t = self.text
        begin_2d(w, h)
        rect2d(0, 0, w, h, (0, 0, 0, 0.78))
        t.draw("HOW MANY PLAYERS?", w / 2, 36, 76, (255, 210, 60), "c")
        t.draw("Every player gets their own screen. Everyone picks a vehicle, then you choose a game mode.", w / 2, 116, 26,
               (210, 210, 215), "c")
        for i, r in enumerate(self.pc_rects(w, h)):
            sel = i == self.pc_sel
            rect2d(r[0], r[1], r[2], r[3], (1.0, 0.8, 0.2, 0.30) if sel else (1, 1, 1, 0.08))
            frame2d(r[0], r[1], r[2], r[3], (1, 1, 1, 0.5 if sel else 0.2), 2.0)
            t.draw("%d" % (i + 1), r[0] + r[2] / 2, r[1] + 10, 110, (255, 255, 255) if sel else (200, 200, 205), "c")
            t.draw("PLAYER" if i == 0 else "PLAYERS", r[0] + r[2] / 2, r[1] + 124, 32, (255, 215, 90), "c")
            for j in range(i + 1):
                c = MP_COLS[j]
                rect2d(r[0] + 22 + j * 56, r[1] + 180, 46, 10, (c[0], c[1], c[2], 0.95))
        y = 410
        for j in range(4):
            c = MP_COLS[j]
            t.draw("%s   %s" % (MP_NAMES[j], MP_CTRL[j]), w / 2, y + j * 38, 27,
                   (int(c[0] * 255), int(c[1] * 255), int(c[2] * 255)), "c")
        t.draw("SPLIT SCREEN:  %s     (press V to change)" % ("VERTICAL - side by side" if SETTINGS["split"] == 0
                                                                else "HORIZONTAL - stacked"), w / 2, h - 96, 28,
               (150, 220, 255), "c")
        t.draw("1 / 2 / 3 / 4  or  LEFT / RIGHT + ENTER", w / 2, h - 50, 26, (255, 210, 60), "c")
        end_2d()

    def draw_mp_garage_banner(self, w, h):
        i = self.pick_i
        c = MP_COLS[i]
        col = (int(c[0] * 255), int(c[1] * 255), int(c[2] * 255))
        begin_2d(w, h)
        rect2d(0, 0, w, 8, (c[0], c[1], c[2], 0.95))
        self.text.draw("PLAYER %d  -  CHOOSE YOUR VEHICLE" % (i + 1), 24, 18, 40, col)
        self.text.draw("Controls: " + MP_CTRL[i], 24, 66, 22, (230, 230, 230))
        self.text.draw("Ground vehicles only (car / bike / truck)", w - 24, 22, 20, (190, 190, 195), "r")
        end_2d()

    # ---- split-screen drawing (1 player = full screen, 2-4 players = equal strips) ----
    def vp_cells(self, W, H, n):
        gap = 6
        cells = []
        if SETTINGS["split"] == 0:                       # vertical split: players side by side
            cw = (W - gap * (n - 1)) // n
            for i in range(n):
                cells.append((i * (cw + gap), 0, cw, H))
        else:                                            # horizontal split: players stacked
            ch = (H - gap * (n - 1)) // n
            for i in range(n):
                cells.append((0, i * (ch + gap), W, ch))
        return cells

    def draw_cell_hud(self, i, vw, vh):
        t, m, p = self.text, self.mode, self.pool[i]
        c = MP_COLS[i]
        col = (int(c[0] * 255), int(c[1] * 255), int(c[2] * 255))
        rect2d(0, 0, vw, 6, (c[0], c[1], c[2], 0.95))
        if self.world.kind in ("city", "terrain") and SETTINGS["minimap"]:
            self.draw_minimap(vw, vh)
        # ---- top right: vehicle + everybody's score ----
        t.draw("%s  %s" % (MP_NAMES[i], VEHICLES[p.mi]["name"]), vw - 16, 12, 28, col, "r")
        for k, (j, txt, out) in enumerate(m.board()):
            cj = MP_COLS[j]
            t.draw("%s  %s%s" % (MP_NAMES[j], txt, "  OUT" if out else ""), vw - 16, 46 + k * 24, 20,
                   (int(cj[0] * 255), int(cj[1] * 255), int(cj[2] * 255)), "r")
        # ---- bottom: speed, nitro, damage ----
        t.draw("%d" % int(abs(p.vf) * 3.6), 18, vh - 96, 64, (255, 255, 255))
        t.draw("km/h", 18, vh - 30, 22, (210, 210, 215))
        rect2d(vw - 216, vh - 34, 200, 12, (0, 0, 0, 0.55))
        rect2d(vw - 214, vh - 32, 196 * clamp(p.nitro, 0, 1), 8, (1.0, 0.6, 0.1, 1.0) if p.boosting else (0.2, 0.7, 1.0, 1.0))
        t.draw("NITRO", vw - 16, vh - 58, 18, (200, 220, 255), "r")
        if p.damage > 0.02:
            rect2d(vw - 216, vh - 76, 200, 10, (0, 0, 0, 0.55))
            rect2d(vw - 214, vh - 74, 196 * p.damage, 6, (0.3 + 0.7 * p.damage, 0.9 - 0.7 * p.damage, 0.2, 0.95))
            t.draw("DAMAGE", vw - 16, vh - 100, 18, (255, 200, 190), "r")
        if m.t < 14 and m.phase in ("count", "run"):
            t.draw(MP_CTRL[i].split("   ")[0] + "   " + MP_CTRL[i].split("   ")[1], vw / 2, vh - 30, 20, col, "c",
                   alpha=clamp((14 - m.t) / 2.0, 0, 1))
        # ---- mode HUD, popups, countdown, flash ----
        m.hud(vw, vh)
        shown = [pu for pu in m.popups if pu.get("pl") in (None, i)]
        for k, pu in enumerate(reversed(shown)):
            f = pu["life"] / pu["max"]
            t.draw(pu["t"], vw / 2, vh * 0.33 + k * 52 - (1 - f) * 40, pu["s"], pu["c"], "c", alpha=clamp(pu["life"] * 2.0, 0, 1))
        if m.phase == "count" and m.has_countdown:
            cnt = int(math.ceil(m.count))
            frac = m.count - math.floor(m.count)
            t.draw(str(cnt), vw / 2, vh * 0.30, int(110 + 120 * frac), (255, 230, 90), "c", alpha=clamp(0.3 + frac, 0, 1))
        if m.flash > 0.01:
            rect2d(0, 0, vw, vh, (m.flash_col[0], m.flash_col[1], m.flash_col[2], m.flash * 0.6))
        # ---- knocked out ----
        if p.out:
            rect2d(0, 0, vw, vh, (0, 0, 0, 0.45))
            red = "CRASH" in p.out_reason or "WREC" in p.out_reason
            t.draw(p.out_reason, vw / 2, vh * 0.28, 84, (255, 80, 70) if red else (90, 150, 255), "c")
            t.draw("YOU ARE OUT", vw / 2, vh * 0.28 + 98, 34, (255, 255, 255), "c")
            others = [j for j in range(self.np_run) if not self.pool[j].out]
            t.draw("watching the others..." if others else "Everyone is out!", vw / 2, vh * 0.28 + 142, 24, (225, 225, 230), "c")

    def render_multi(self, W, H, st):
        n = self.np_run
        for i, (x, y, cw, ch) in enumerate(self.vp_cells(W, H, n)):
            gy = int(H - y - ch)
            glViewport(int(x), gy, int(cw), int(ch))
            glEnable(GL_SCISSOR_TEST)                    # re-armed for EVERY cell (the minimap switches it off)
            glScissor(int(x), gy, int(cw), int(ch))
            self.vp_cell = (int(x), gy, int(cw), int(ch))
            glClear(GL_COLOR_BUFFER_BIT | GL_DEPTH_BUFFER_BIT)
            draw_sky(cw, ch, live=True)
            self.set_slot(i)
            self.render_play(cw, ch)
            u = clamp(min(cw / 700.0, ch / 400.0), 0.5, 1.0)
            vw, vh = cw / u, ch / u
            self.vp_map = (int(x), gy, u, vh)
            begin_2d(vw, vh)
            self.draw_rain(vw, vh)
            self.draw_cell_hud(i, vw, vh)
            end_2d()
        self.vp_cell = self.vp_map = None
        glDisable(GL_SCISSOR_TEST)
        glViewport(0, 0, W, H)
        self.set_slot(0)
        begin_2d(W, H)
        for (x, y, cw, ch) in self.vp_cells(W, H, n)[1:]:      # dividers between the cells
            if SETTINGS["split"] == 0:
                rect2d(x - 6, 0, 6, H, (0, 0, 0, 1))
            else:
                rect2d(0, y - 6, W, 6, (0, 0, 0, 1))
        if self.toast[1] > 0:
            self.text.draw(self.toast[0], W / 2, H / 2 - 20, 34, (255, 255, 255), "c", alpha=clamp(self.toast[1], 0, 1))
        if self.paused:
            rect2d(0, 0, W, H, (0, 0, 0, 0.62))
            self.text.draw("PAUSED", W / 2, H / 2 - 150, 100, (255, 255, 255), "c")
            for k, o in enumerate(["ENTER / P : resume", "R : restart", "Q : quit to menu"]):
                self.text.draw(o, W / 2, H / 2 - 20 + k * 46, 36, (255, 215, 90), "c")
        if st == "result":
            self.draw_result(W, H)
        end_2d()

    def update_play_mp(self, dt, active):
        m, w = self.mode, self.world
        raw = pygame.key.get_pressed()
        n = self.np_run
        for i in range(n):
            self.set_slot(i)
            p = self.player
            keys = SlotKeys(raw, (PLANE_KEYMAPS if getattr(m, "plane_keys", False) else SLOT_KEYMAPS)[i])
            enabled = active and m.enabled and m.phase != "end" and not p.out
            p.update(dt, keys, w, m.hit_cars(), enabled)
            m.update_traffic(dt, i, p)
            if w.kind == "city":
                w.stream(p.x, p.z, 2 if w.grid > 12 else 0)
            self.cam.update(p, dt)
            self.update_effects(dt, keys, enabled)
        if active and m.phase != "over":
            m.update(dt)
        al = [i for i in range(n) if not self.pool[i].out]
        self.set_slot(al[0] if al else 0)
        self.update_sound(dt, SlotKeys(raw, SLOT_KEYMAPS[self.pi]), active and m.enabled and m.phase != "end")
        self.set_slot(0)

    def garage_confirm(self):
        mi = self.sel_mi
        if self.garage_return == "mp" and VEHICLES[mi]["cat"] == "plane":
            self.say("Planes are single-player only")
            self.audio.play("fail", 0.5)
            return
        if not self.is_owned(mi):
            pr = veh_price(mi)
            if self.save.get("coins", 0) >= pr:
                self.save["coins"] -= pr
                self.save["owned"].append(mi)
                write_save(self.save)
                self.say("Unlocked %s!" % VEHICLES[mi]["name"])
                self.audio.play("star")
                self.blip = 1.2
            else:
                self.say("Need %d more coins" % (pr - self.save.get("coins", 0)))
                self.audio.play("fail", 0.5)
            return
        self.garage_repair_check()
        self.garage_leave(False)

    def garage_upgrade(self, idx):
        mi = self.sel_mi
        if not self.is_owned(mi):
            self.say("Unlock it first!")
            self.audio.play("fail", 0.5)
            return
        lv = self.save["upg"].setdefault(str(mi), [0, 0, 0])
        if lv[idx] >= 3:
            self.say("Already maxed")
            return
        cost = upg_cost(mi, lv[idx])
        if self.save.get("coins", 0) < cost:
            self.say("Need %d more coins" % (cost - self.save.get("coins", 0)))
            self.audio.play("fail", 0.5)
            return
        self.save["coins"] -= cost
        lv[idx] += 1
        write_save(self.save)
        self.say("%s upgraded to level %d" % (("Engine", "Tyres", "Nitro")[idx], lv[idx]))
        self.audio.play("ding")
        self.blip = 1.2

    def update_env(self, dt):
        E = ENV
        E["tod"] = (E["tod"] + dt / 300.0 * TFLOW[SETTINGS["tflow"]]) % 1.0
        if E["mode"] == "auto":
            E["rain_t"] -= dt
            if E["rain_t"] <= 0:
                E["target"] = random.choice([0.0, 0.0, 0.0, 1.0, 0.6])
                E["rain_t"] = random.uniform(45.0, 110.0)
            target = E["target"]
            ts = tf = 0.0
        else:
            target = 1.0 if E["mode"] == "rain" else 0.0
            ts = 1.0 if E["mode"] == "snow" else 0.0
            tf = 1.0 if E["mode"] == "fog" else 0.0
        E["rain"] += clamp(target - E["rain"], -dt * 0.12, dt * 0.12)
        E["snow"] += clamp(ts - E["snow"], -dt * 0.12, dt * 0.12)
        E["fog"] += clamp(tf - E["fog"], -dt * 0.12, dt * 0.12)
        E["wet"] = E["rain"] > 0.45 or E["snow"] > 0.45
        E["ice"] = E["snow"] > 0.45

    def draw_damage_hud(self, w, h):
        p, t = self.player, self.text
        d = p.damage
        if d < 0.02:
            return
        x, y = 18, 214
        col = (0.3 + 0.7 * d, 0.9 - 0.7 * d, 0.2)
        rect2d(x, y + 22, 190, 10, (0, 0, 0, 0.55))
        rect2d(x, y + 22, 190 * d, 10, (col[0], col[1], col[2], 0.95))
        if d >= 1.0 and int(self.t * 4) % 2 == 0:
            t.draw("WRECKED  (visit the garage to repair)", x, y - 2, 20, (255, 80, 60))
        else:
            t.draw("DAMAGE %d%%" % int(d * 100), x, y - 2, 20, (255, 255, 255))

    def draw_snow(self, w, h, s):
        rect2d(0, 0, w, h, (0.85, 0.88, 0.95, 0.10 * s))
        glColor4f(1.0, 1.0, 1.0, 0.85)
        glPointSize(3.5)
        glBegin(GL_POINTS)
        for i in range(int(300 * s)):
            sp = 55.0 + (i % 5) * 18.0
            y = (i * 53.7 + self.t * sp) % (h + 20.0) - 10.0
            x = (i * 97.3 + math.sin(self.t * 1.1 + i) * 28.0) % (w + 40.0) - 20.0
            glVertex2f(x, y)
        glEnd()

    def draw_rain(self, w, h):
        if ENV["snow"] >= 0.04:
            self.draw_snow(w, h, ENV["snow"])
        if ENV["fog"] >= 0.04:
            rect2d(0, 0, w, h, (0.82, 0.84, 0.88, 0.10 * ENV["fog"]))
        r = ENV["rain"]
        if r < 0.04:
            return
        rect2d(0, 0, w, h, (0.08, 0.10, 0.14, 0.16 * r))
        glColor4f(0.82, 0.88, 1.0, 0.30 * r + 0.1)
        glBegin(GL_LINES)
        n = int(220 * r)
        for i in range(n):
            sp = 0.8 + 0.5 * ((i * 7) % 5) / 5.0
            y = (i * 53.7 + self.t * 1100.0 * sp) % (h + 60.0) - 30.0
            x = (i * 97.3) % (w + 100.0) - 50.0 - y * 0.12
            glVertex2f(x, y)
            glVertex2f(x - 4.0, y + 20.0 * sp)
        glEnd()

    def go(self, state):
        self.state = state
        self.ui_t = 0.0
        if state in ("menu", "levels", "garage", "stats", "settings", "players", "setup"):
            self.audio.silence()
            self.audio.eng_cur = None

    def commit_car(self):
        own = self.save["owned"]
        for k, v in list(self.cat_sel.items()):
            if v not in own:
                self.cat_sel[k] = CAT_INDEX[k][0]
        if self.sel_mi not in own:
            prev = self.save.get("car", 0)
            self.sel_mi = prev if prev in own else 0
            self.sel_ci = VEHICLES[self.sel_mi]["color"]
        self.save["car"], self.save["color"] = self.sel_mi, self.sel_ci
        self.save["cat_sel"] = dict(self.cat_sel)
        write_save(self.save)

    # ------------------------------------------------------------------ starting / ending modes
    def start(self, factory):
        self.factory = factory
        mode = factory()
        self.mode = mode
        self.world = self.get_world(mode.world_key)
        if self.world.kind == "terrain":
            self.world.set_theme(self.scenery)
            self.world.set_ramps(getattr(mode, "ramps", False))
        self.np_run = self.nplayers if getattr(mode, "mp", False) else 1
        self.set_slot(0)
        p = self.player
        if getattr(mode, "needs_plane", False) and VEHICLES[self.sel_mi]["cat"] != "plane":
            pm = self.cat_sel["plane"]
            p.set_car(pm, COLORS[VEHICLES[pm]["color"]][1])
        elif getattr(mode, "monster_only", False):                 # monster modes: you always drive a monster truck
            mt = self.sel_mi if (self.sel_mi in MONSTER_IDS and self.is_owned(self.sel_mi)) else MONSTER_IDS[0]
            p.set_car(mt, COLORS[VEHICLES[mt]["color"]][1])
        elif getattr(mode, "no_plane", False) and VEHICLES[self.sel_mi]["cat"] == "plane":
            cm = self.cat_sel["car"]
            p.set_car(cm, COLORS[VEHICLES[cm]["color"]][1])
        else:
            p.set_car(self.sel_mi, COLORS[self.sel_ci][1])
        p.autobrake = False
        p.hold = False
        p.damage = 0.0
        p.manual = False
        p.place(self.world.spawn_pose(mode))
        if self.np_run > 1:
            base = self.world.spawn_pose(mode)
            n = self.np_run
            for i in range(n):
                q = self.pool[i]
                sel = self.pl_sel[i] if i < len(self.pl_sel) and self.pl_sel[i] else (self.cat_sel["car"], VEHICLES[self.cat_sel["car"]]["color"])
                mi, ci = sel
                if getattr(mode, "monster_only", False):
                    if mi not in MONSTER_IDS or mi not in self.save["owned"]:
                        mi = MONSTER_IDS[i % len(MONSTER_IDS)]
                        ci = VEHICLES[mi]["color"]
                elif getattr(mode, "needs_plane", False):
                    if VEHICLES[mi]["cat"] != "plane" or mi not in self.save["owned"]:
                        mi = self.cat_sel["plane"]
                        ci = VEHICLES[mi]["color"]
                elif VEHICLES[mi]["cat"] == "plane" or mi not in self.save["owned"]:
                    mi = self.cat_sel["car"]
                    ci = VEHICLES[mi]["color"]
                q.set_car(mi, COLORS[ci][1])
                q.autobrake = False
                q.hold = False
                q.damage = 0.0
                q.manual = False
                q.out = False
                q.out_reason = ""
                q.crash_cd = 0.0
                if self.world.kind == "highway":
                    pose = (HW_FWD[(1, 2, 0, 3)[i]], 0.0, 0.0)
                else:
                    bx, bz, bh = base
                    lat = 2.0 * (i - (n - 1) / 2.0)
                    pose = (bx + math.cos(bh) * lat - math.sin(bh) * 5.0 * i, bz - math.sin(bh) * lat - math.cos(bh) * 5.0 * i, bh)
                q.place(pose)
        else:
            p.out = False
        for sk in self.skid_list:
            sk.clear()
        self.particles.clear()
        mode.setup()
        self.traffic = mode.traffic
        for c in self.cam_pool:
            c.shake = 0.0
        for i in range(self.np_run):
            self.cam_pool[i].h = self.pool[i].h
        self.set_slot(0)
        self.paused = False
        self.result = None
        self.go("play")
        self.audio.silence()
        self.say(mode.title)

    def show_result(self, r):
        self.result = r
        self.result_t = 0.0
        self.stars_played = 0
        self.res_sel = 0
        notes = []
        ex = r["extra"]
        if r["level"] and r["win"]:
            n = str(r["level"]["n"])
            if r["stars"] > self.save["stars"].get(n, 0):
                self.save["stars"][n] = r["stars"]
        if ex.get("score") is not None:
            key = ex["best_key"]
            if ex["score"] > self.save["best"].get(key, 0):
                self.save["best"][key] = ex["score"]
                notes.append("NEW BEST SCORE!")
            else:
                notes.append("Best score  %d" % self.save["best"].get(key, 0))
        if ex.get("best_et"):
            old = self.save["best"].get("drag_et")
            if old is None or ex["best_et"] < old:
                self.save["best"]["drag_et"] = ex["best_et"]
                notes.append("NEW BEST TIME!")
        self.stat("races", 1)
        if r["win"]:
            reward = (25 + 15 * int(r.get("stars") or 0)) if r["level"] else ex.get("reward", 40)
            self.save["coins"] = self.save.get("coins", 0) + reward
            self.stat("wins", 1)
            self.stat("earned", reward)
            if reward > 0:
                notes.append("+%d coins" % reward)
        r["notes"] = notes
        write_save(self.save)
        self.audio.play("fanfare" if r["win"] else "fail")
        self.confetti = []
        if r["win"]:
            for _ in range(140):
                self.confetti.append([random.uniform(0, 1), random.uniform(-0.3, 0.0), random.uniform(-0.05, 0.05),
                                      random.uniform(0.15, 0.5), random.choice(
                                          [(1, .3, .3), (.3, 1, .4), (.3, .6, 1), (1, .9, .2), (1, .4, 1)]),
                                      random.uniform(0, 6.28)])
        self.state = "result"
        self.ui_t = 0.0

    def next_level(self):
        r = self.result
        if r and r["level"] and r["win"] and r["level"]["n"] < 50:
            lv = LEVELS[r["level"]["n"]]
            self.level_sel = lv["n"] - 1
            self.start(lambda: build_story_mode(self, lv))
            return True
        return False

    def level_stars(self, n):
        return self.save["stars"].get(str(n), 0)

    def level_unlocked(self, n):
        return n == 1 or self.save.get("unlock_all") or self.level_stars(n - 1) > 0

    # ------------------------------------------------------------------ main loop
    def run(self):
        while self.running:
            dt = min(self.clock.tick(FPS_LIMIT) / 1000.0, 0.05)
            self.t += dt
            self.ui_t += dt
            self.handle_events()
            self.update(dt)
            self.render()
            pygame.display.flip()
        self.save["mute"] = self.audio.muted
        write_save(self.save)
        pygame.quit()

    # ------------------------------------------------------------------ input
    def handle_events(self):
        for e in pygame.event.get():
            if e.type == pygame.QUIT:
                self.running = False
            elif e.type == pygame.KEYDOWN:
                if e.key == pygame.K_m:
                    self.say("Sound OFF" if self.audio.toggle_mute() else "Sound ON")
                    self.save["mute"] = self.audio.muted
                    continue
                getattr(self, "key_" + self.state)(e.key)
            elif e.type == pygame.MOUSEMOTION:
                self.mouse_move(e)
            elif e.type == pygame.MOUSEBUTTONDOWN and e.button == 1:
                self.mouse_click(e.pos)

    def menu_rects(self, w, h):
        per = 7
        step = min(62.0, (h - 300.0) / per)
        return [(40 + (i // per) * 370, 200 + (i % per) * step, 350, step - 9) for i in range(len(MENU_ITEMS))]

    def level_rects(self, w, h):
        tile = min((w - 120) / 10.0, (h - 340) / 5.0)
        x0, y0 = (w - 10 * tile) / 2.0, 120
        return [(x0 + (n % 10) * tile, y0 + (n // 10) * tile, tile - 8, tile - 8) for n in range(50)]

    def result_rects(self, w, h):
        names = self.result_buttons()
        bw, gap = 230, 20
        x0 = w / 2 - (len(names) * bw + (len(names) - 1) * gap) / 2
        return [(x0 + i * (bw + gap), h - 150, bw, 54) for i in range(len(names))]

    def result_buttons(self):
        r = self.result
        names = ["RETRY"]
        if r and r["level"] and r["win"] and r["level"]["n"] < 50:
            names.append("NEXT LEVEL")
        names.append("MENU")
        return names

    @staticmethod
    def hit(rect, pos):
        return rect[0] <= pos[0] <= rect[0] + rect[2] and rect[1] <= pos[1] <= rect[1] + rect[3]

    def mouse_move(self, e):
        w, h = window_size()
        if self.state == "garage" and e.buttons[0]:
            self.garage_yaw -= e.rel[0] * 0.008
        elif self.state == "garage" and self.g_stage == "cat":
            for i, r in enumerate(self.cat_rects(w, h)):
                if self.hit(r, e.pos) and i != self.g_cat:
                    self.g_cat = i
                    self.pop = 1.0
                    self.audio.play("ui_move", 0.5)
        elif self.state == "menu":
            for i, r in enumerate(self.menu_rects(w, h)):
                if self.hit(r, e.pos) and i != self.menu_sel:
                    self.menu_sel = i
                    self.audio.play("ui_move", 0.6)
        elif self.state == "players":
            for i, r in enumerate(self.pc_rects(w, h)):
                if self.hit(r, e.pos) and i != self.pc_sel:
                    self.pc_sel = i
                    self.audio.play("ui_move", 0.5)
        elif self.state == "settings":
            for i, r in enumerate(self.set_rects(w, h)):
                if self.hit(r, e.pos) and i != self.set_sel:
                    self.set_sel = i
                    self.audio.play("ui_move", 0.4)
        elif self.state == "levels":
            for i, r in enumerate(self.level_rects(w, h)):
                if self.hit(r, e.pos) and i != self.level_sel:
                    self.level_sel = i
                    self.audio.play("ui_move", 0.4)
        elif self.state == "result":
            for i, r in enumerate(self.result_rects(w, h)):
                if self.hit(r, e.pos):
                    self.res_sel = i

    def mouse_click(self, pos):
        w, h = window_size()
        if self.state == "menu":
            for i, r in enumerate(self.menu_rects(w, h)):
                if self.hit(r, pos):
                    self.menu_sel = i
                    self.menu_action(MENU_ITEMS[i][1])
        elif self.state == "stats":
            self.go("menu")
        elif self.state == "players":
            for i, r in enumerate(self.pc_rects(w, h)):
                if self.hit(r, pos):
                    self.choose_players(i + 1)
        elif self.state == "setup":
            for i, r in enumerate(self.su_rects(w, h)):
                if self.hit(r, pos):
                    self.su_sel = i
                    if self.su_rows[i] == "go":
                        self.setup_go()
                    else:
                        self.setup_change(1 if pos[0] > r[0] + r[2] * 0.5 else -1)
        elif self.state == "settings":
            hit_any = False
            for i, r in enumerate(self.set_rects(w, h)):
                if self.hit(r, pos):
                    self.set_sel = i
                    self.set_change(i, 1 if (pos[0] > r[0] + r[2] * 0.5 or i != 0) else -1)
                    hit_any = True
            if not hit_any:
                self.go("menu")
        elif self.state == "levels":
            for i, r in enumerate(self.level_rects(w, h)):
                if self.hit(r, pos):
                    self.level_sel = i
                    self.start_level(i)
        elif self.state == "garage":
            self.garage_click(pos)
        elif self.state == "result":
            for i, r in enumerate(self.result_rects(w, h)):
                if self.hit(r, pos):
                    self.res_sel = i
                    self.result_action(i)

    # ---- menu ----
    def key_menu(self, k):
        n = len(MENU_ITEMS)
        if k in (pygame.K_DOWN, pygame.K_s):
            self.menu_sel = (self.menu_sel + 1) % n
            self.audio.play("ui_move", 0.6)
        elif k in (pygame.K_UP, pygame.K_w):
            self.menu_sel = (self.menu_sel - 1) % n
            self.audio.play("ui_move", 0.6)
        elif k in (pygame.K_LEFT, pygame.K_a):
            self.menu_sel = max(0, self.menu_sel - 7)
            self.audio.play("ui_move", 0.6)
        elif k in (pygame.K_RIGHT, pygame.K_d):
            self.menu_sel = min(n - 1, self.menu_sel + 7)
            self.audio.play("ui_move", 0.6)
        elif k in (pygame.K_RETURN, pygame.K_KP_ENTER, pygame.K_SPACE):
            self.menu_action(MENU_ITEMS[self.menu_sel][1])
        elif k == pygame.K_ESCAPE:
            self.running = False

    def menu_action(self, a):
        self.audio.play("ui_select")
        self._act = a
        if a == "story" and self.nplayers > 1:
            self.say("Story mode is single-player: Player 1 only")
        if a == "players":
            self.pc_sel = self.nplayers - 1
            self.pc_from_menu = True
            self.go("players")
        elif a == "story":
            self.go("levels")
        elif a == "traffic":
            self.begin(lambda: MPTrafficMode(self) if self.nplayers > 1 else TrafficRunMode(self))
        elif a == "city":
            self.begin(lambda: MPCityMode(self) if self.nplayers > 1 else CheckpointMode(self))
        elif a == "drag":
            self.begin(lambda: MPDragMode(self) if self.nplayers > 1 else DragMode(self))
        elif a == "open":
            self.begin(lambda: MPOpenMode(self) if self.nplayers > 1 else FreeDriveMode(self))
        elif a == "rings":
            self.begin(lambda: MPRingsMode(self) if self.nplayers > 1 else RingsMode(self))
        elif a == "monster":
            self.begin(lambda: MPMonsterMode(self) if self.nplayers > 1 else MonsterMode(self))
        elif a == "stunts":
            self.begin(lambda: MPStuntMode(self) if self.nplayers > 1 else StuntMode(self))
        elif a == "daily":
            self.start_daily()
        elif a == "terrain":
            self.begin(lambda: TerrainMode(self))
        elif a == "hillrace":
            self.begin(lambda: HillRaceMode(self))
        elif a == "hillclimb":
            self.begin(lambda: HillClimbMode(self))
        elif a == "police":
            self.begin(lambda: MPPoliceMode(self) if self.nplayers > 1 else PoliceMode(self))
        elif a == "delivery":
            self.begin(lambda: MPDeliveryMode(self) if self.nplayers > 1 else DeliveryMode(self))
        elif a == "settings":
            self.set_sel = 0
            self.go("settings")
        elif a == "garage":
            self.open_garage("menu")
        elif a == "stats":
            self.go("stats")
        elif a == "sound":
            self.audio.toggle_mute()
            self.save["mute"] = self.audio.muted
        elif a == "quit":
            self.running = False

    # ---- level select ----
    def key_levels(self, k):
        s = self.level_sel
        if k == pygame.K_ESCAPE:
            self.audio.play("ui_back")
            self.go("menu")
        elif k in (pygame.K_RIGHT, pygame.K_d):
            self.level_sel = min(49, s + 1)
        elif k in (pygame.K_LEFT, pygame.K_a):
            self.level_sel = max(0, s - 1)
        elif k in (pygame.K_DOWN, pygame.K_s):
            self.level_sel = min(49, s + 10)
        elif k in (pygame.K_UP, pygame.K_w):
            self.level_sel = max(0, s - 10)
        elif k in (pygame.K_RETURN, pygame.K_KP_ENTER, pygame.K_SPACE):
            self.start_level(s)
        elif k == pygame.K_F9:
            self.save["unlock_all"] = True
            write_save(self.save)
            self.say("All levels unlocked")
        if self.level_sel != s:
            self.audio.play("ui_move", 0.4)

    def start_level(self, i):
        lv = LEVELS[i]
        if not self.level_unlocked(lv["n"]):
            self.audio.play("fail", 0.4)
            self.say("Finish level %d first" % (lv["n"] - 1))
            return
        self.audio.play("ui_select")
        self.start(lambda: build_story_mode(self, lv))

    # ---- garage ----
    def open_garage(self, ret):
        self.garage_return = ret
        self.go("garage")
        self.g_stage = "cat"
        self.g_cat = CAT_KEYS.index(VEHICLES[self.sel_mi]["cat"])
        self.blip = 1.2
        self.g_rn = 0.0

    def garage_leave(self, back):
        if self.garage_return == "mp":
            self.mp_garage_done(back)
            return
        self.commit_car()
        self.pl_sel[0:1] = [(self.sel_mi, self.sel_ci)]
        self.audio.play("ui_back" if back else "ui_select")
        if self.garage_return == "play":
            self.player.set_car(self.sel_mi, COLORS[self.sel_ci][1])
            self.go("play")
            self.audio.silence()
        else:
            self.go("menu")

    def garage_enter_cat(self, i):
        self.g_cat = i
        key = CATS[i]["key"]
        mi = self.cat_sel[key]
        if mi != self.sel_mi:
            self.sel_ci = VEHICLES[mi]["color"]
        self.sel_mi = mi
        self.g_stage = "pick"
        self.pop = 1.0
        self.blip = 1.2
        self.audio.play("ui_select")

    def garage_pick(self, step):
        key = CATS[self.g_cat]["key"]
        lst = CAT_INDEX[key]
        self.sel_mi = lst[(lst.index(self.sel_mi) + step) % len(lst)] if self.sel_mi in lst else lst[0]
        self.cat_sel[key] = self.sel_mi
        self.sel_ci = VEHICLES[self.sel_mi]["color"]
        self.pop = 1.0
        self.blip = 1.2
        self.audio.play("ui_move")

    def garage_cat_switch(self, i):
        key = CATS[i]["key"]
        self.g_cat = i
        self.sel_mi = self.cat_sel[key]
        self.sel_ci = VEHICLES[self.sel_mi]["color"]
        self.pop = 1.0
        self.blip = 1.2
        self.audio.play("ui_move")

    def key_garage(self, k):
        enter = k in (pygame.K_RETURN, pygame.K_KP_ENTER, pygame.K_SPACE)
        if self.g_stage == "cat":
            n = len(CATS)
            if k == pygame.K_ESCAPE:
                self.garage_leave(True)
            elif enter:
                self.garage_enter_cat(self.g_cat)
            elif k in (pygame.K_RIGHT, pygame.K_d, pygame.K_DOWN, pygame.K_s, pygame.K_TAB):
                self.g_cat = (self.g_cat + 1) % n
                self.pop = 1.0
                self.audio.play("ui_move")
            elif k in (pygame.K_LEFT, pygame.K_a, pygame.K_UP, pygame.K_w):
                self.g_cat = (self.g_cat - 1) % n
                self.pop = 1.0
                self.audio.play("ui_move")
            return
        if k == pygame.K_ESCAPE:                      # back to the type menu
            self.g_stage = "cat"
            self.audio.play("ui_back")
            self.audio.silence()
        elif enter:
            self.garage_confirm()
        elif k in (pygame.K_1, pygame.K_2, pygame.K_3, pygame.K_KP1, pygame.K_KP2, pygame.K_KP3):
            self.garage_upgrade({pygame.K_1: 0, pygame.K_2: 1, pygame.K_3: 2,
                                 pygame.K_KP1: 0, pygame.K_KP2: 1, pygame.K_KP3: 2}[k])
        elif k in (pygame.K_RIGHT, pygame.K_d):
            self.garage_pick(1)
        elif k in (pygame.K_LEFT, pygame.K_a):
            self.garage_pick(-1)
        elif k == pygame.K_TAB:
            self.garage_cat_switch((self.g_cat + 1) % len(CATS))
        elif k in (pygame.K_UP, pygame.K_w):
            self.sel_ci = (self.sel_ci + 1) % len(COLORS)
            self.audio.play("ui_move", 0.7)
        elif k in (pygame.K_DOWN, pygame.K_s):
            self.sel_ci = (self.sel_ci - 1) % len(COLORS)
            self.audio.play("ui_move", 0.7)

    def cat_rects(self, w, h):
        gap = 18
        cw = min(300.0, (w - 80.0 - 3 * gap) / 4.0)
        x0 = w / 2.0 - (4 * cw + 3 * gap) / 2.0
        return [(x0 + i * (cw + gap), h - 270, cw, 190) for i in range(4)]

    def tab_rects(self, w, h):
        tw, gap = 150, 10
        x0 = w / 2.0 - (4 * tw + 3 * gap) / 2.0
        return [(x0 + i * (tw + gap), 98, tw, 40) for i in range(4)]

    def swatch_rects(self, w, h):
        sw, gap = 34, 10
        total = len(COLORS) * (sw + gap) - gap
        x = w / 2.0 - total / 2.0
        return [(x + i * (sw + gap), h - 128, sw, sw) for i in range(len(COLORS))]

    def garage_click(self, pos):
        w, h = window_size()
        if self.g_stage == "cat":
            for i, r in enumerate(self.cat_rects(w, h)):
                if self.hit(r, pos):
                    self.garage_enter_cat(i)
            return
        for i, r in enumerate(self.tab_rects(w, h)):
            if self.hit(r, pos) and i != self.g_cat:
                self.garage_cat_switch(i)
                return
        for i, r in enumerate(self.swatch_rects(w, h)):
            if self.hit(r, pos):
                self.sel_ci = i
                self.audio.play("ui_move", 0.7)
                return
        if abs(pos[1] - h / 2) < 70:
            if pos[0] < w * 0.16:
                self.garage_pick(-1)
            elif pos[0] > w * 0.84:
                self.garage_pick(1)

    # ---- playing ----
    def key_play(self, k):
        m, p = self.mode, self.player
        if self.paused:
            if k in (pygame.K_ESCAPE, pygame.K_p, pygame.K_RETURN):
                self.paused = False
                self.audio.play("ui_select")
            elif k == pygame.K_r:
                self.start(self.factory)
            elif k == pygame.K_q:
                self.go("menu")
            elif k == pygame.K_g and m.key == "open":
                self.open_garage("play")
            return
        if k in (pygame.K_ESCAPE, pygame.K_p):
            self.paused = True
            self.audio.silence()
            self.audio.play("ui_back", 0.6)
        elif k == pygame.K_y and self.np_run == 1:
            self.lights_mode = (self.lights_mode + 1) % 3
            self.say("Headlights: " + ("auto (on at night)", "on", "off")[self.lights_mode])
            self.audio.play("ui_select", 0.5)
        elif k == pygame.K_b and self.np_run == 1:
            self.drift_on = not self.drift_on
            self.say("DRIFT MODE ON  (B to turn off)" if self.drift_on else "Drift mode off")
            self.audio.play("ui_select", 0.6)
        elif k == pygame.K_c:
            for cm in self.cam_pool:
                cm.next_mode()
            self.say("Camera: " + self.cam.name)
        elif k in RESPAWN_KEYS and m.key not in ("drag", "rings") and m.phase in ("run", "count") \
                and RESPAWN_KEYS[k] < self.np_run and (k == pygame.K_r or self.np_run > 1):
            si = RESPAWN_KEYS[k]
            if not self.pool[si].out:
                self.pool[si].respawn(self.world)
                self.skid_list[si].clear()
                self.say("Back on the road")
        elif k == pygame.K_F1:
            self.show_help = not self.show_help
        elif k == pygame.K_F2:
            ENV["mode"] = WEATHER_MODES[(WEATHER_MODES.index(ENV["mode"]) + 1) % len(WEATHER_MODES)]
            self.say("Weather: " + WEATHER_SET_NAMES[ENV["mode"]].lower())
        elif k == pygame.K_F3:
            marks = [0.30, 0.50, 0.74, 0.95]
            i = (min(range(4), key=lambda j: abs(marks[j] - ENV["tod"])) + 1) % 4
            ENV["tod"] = marks[i]
            self.say("Time of day: " + ("morning", "noon", "evening", "night")[i])
        elif k == pygame.K_e:
            p.shift_up()
        elif k == pygame.K_q:
            p.shift_down()
        elif k == pygame.K_t and m.key == "drag" and m.t_green is None:
            self.drag_manual = not self.drag_manual
            p.manual = self.drag_manual
            self.say("Manual gears" if self.drag_manual else "Auto gears")
        elif k == pygame.K_g and m.key == "open":
            self.open_garage("play")

    # ---- results ----
    def key_result(self, k):
        n = len(self.result_buttons())
        if k in (pygame.K_RIGHT, pygame.K_d):
            self.res_sel = (self.res_sel + 1) % n
        elif k in (pygame.K_LEFT, pygame.K_a):
            self.res_sel = (self.res_sel - 1) % n
        elif k in (pygame.K_RETURN, pygame.K_KP_ENTER, pygame.K_SPACE):
            self.result_action(self.res_sel)
        elif k == pygame.K_r:
            self.result_action(0)
        elif k == pygame.K_n:
            if "NEXT LEVEL" in self.result_buttons():
                self.result_action(1)
        elif k == pygame.K_ESCAPE:
            self.result_action(n - 1)

    def result_action(self, i):
        name = self.result_buttons()[i]
        self.audio.play("ui_select")
        if name == "RETRY":
            self.start(self.factory)
        elif name == "NEXT LEVEL":
            self.next_level()
        else:
            self.go("levels" if self.result["level"] else "menu")

    # ------------------------------------------------------------------ update
    def update(self, dt):
        if self.toast[1] > 0:
            self.toast = (self.toast[0], self.toast[1] - dt)
        self.crash_cd = max(0.0, self.crash_cd - dt)
        st = self.state
        if st in ("play", "result") and not self.paused:
            self.update_env(dt)
        for q in self.pool:
            q.crash_cd = max(0.0, q.crash_cd - dt)
        if st in ("menu", "levels", "stats", "settings", "players", "setup"):
            self.garage_yaw += 0.22 * dt
            self.pop = max(0.0, self.pop - dt * 4.0)
        elif st == "garage":
            self.update_garage(dt)
        elif st == "play":
            if not self.paused:
                self.update_play(dt, True)
        elif st == "result":
            self.result_t += dt
            self.update_play(dt, False)
            for c in self.confetti:
                c[0] += c[2] * dt
                c[1] += c[3] * dt
                c[5] += dt * 6
                if c[1] > 1.1:
                    c[1] = random.uniform(-0.2, 0.0)

    def update_garage(self, dt):
        keys = pygame.key.get_pressed()
        self.garage_yaw += 0.25 * dt
        self.pop = max(0.0, self.pop - dt * 4.0)
        self.blip = max(0.0, self.blip - dt)
        if self.g_stage == "cat":
            self.audio.engine_stop()
            self.audio.horn(False, 0)
            self.g_rn += (0.0 - self.g_rn) * min(1.0, 4.0 * dt)
            self.g_spin += 40.0 * dt
            self.g_prop += 200.0 * dt
            self.g_aux = 0.5 - 0.5 * math.cos(self.t * 0.9)
            return
        thr = 0.0
        target = 0.0
        if keys[pygame.K_r]:
            target, thr = 0.95, 1.0
        elif self.blip > 0:
            ph = 1.0 - self.blip / 1.2
            target, thr = 0.95 * math.sin(math.pi * ph) ** 2, 1.0 if ph < 0.5 else 0.2
        self.g_rn += (target - self.g_rn) * min(1.0, (9.0 if target > self.g_rn else 4.0) * dt)
        self.g_thr += (thr - self.g_thr) * min(1.0, 10.0 * dt)
        self.g_spin += (40.0 + 1200.0 * self.g_rn) * dt
        self.g_prop += (200.0 + 2600.0 * self.g_rn) * dt
        self.g_aux = 0.5 - 0.5 * math.cos(self.t * 0.9)
        a = self.audio
        a.engine_select(self.sel_mi)
        a.engine_update(self.g_rn, self.g_thr, 0.9)
        a.horn(bool(keys[pygame.K_h]), self.sel_mi)

    def update_play(self, dt, active):
        if self.np_run > 1:
            self.update_play_mp(dt, active)
            return
        m, p, w = self.mode, self.player, self.world
        keys = pygame.key.get_pressed()
        enabled = active and m.enabled and m.phase != "end"
        p.drift_mode = self.drift_on
        if w.kind == "terrain":
            w.free_climb = p.model.get("kind") == "monster"
        p.update(dt, keys, w, m.hit_cars(), enabled)
        if active:
            sp = math.hypot(p.vx, p.vz)
            st_ = self.save["stats"]
            st_["dist"] += sp * dt
            st_["time"] += dt
            ct = st_["cat_time"]
            ct[p.model["cat"]] = ct.get(p.model["cat"], 0.0) + dt
            if sp * 3.6 > st_["top"]:
                st_["top"] = sp * 3.6
            if p.y > 2.0:
                st_["air"] += dt
        if self.traffic:
            self.traffic.update(dt, p)
        if active and m.phase != "over":
            m.update(dt)
        if w.kind == "city":
            w.stream(p.x, p.z, 2 if w.grid > 12 else 0)
        self.cam.update(p, dt)
        self.update_effects(dt, keys, enabled)
        self.update_sound(dt, keys, enabled)

    # ------------------------------------------------------------------ effects (particles + skid marks + event sounds)
    def exhaust_pos(self, side, k=1.0):
        p, m = self.player, self.player.model
        fx, fz = math.sin(p.h), math.cos(p.h)
        back = -m["L"] / 2.0 - 0.1 * k
        ex = m.get("exx", m["W"] * 0.22)
        return (p.x + fx * back + (-fz) * side * ex, p.y + m.get("exy", m["yb"] + 0.12),
                p.z + fz * back + fx * side * ex)

    def do_crash_fx(self, p):
        if p.crash_cd > 0:
            return
        p.crash_cd = 0.3
        if self.pi == 0:
            self.stat("crashes", 1)
        hazard = self.world.kind == "terrain" and not _TH.get("buildings") and p.last_hit == "wall"   # rocks, trees, rock walls
        if p.impact > 4.0 and not (hazard and p.impact * 3.6 <= 45.0):
            before = p.damage
            p.damage = min(1.0, p.damage + (p.impact - 4.0) * 0.011)
            if before < 0.5 <= p.damage and self.mode:
                self.mode.popup("ENGINE DAMAGED", (255, 150, 80), 36)
            if before < 1.0 <= p.damage and self.mode:
                self.mode.popup("CAR WRECKED", (255, 80, 60), 44)
        imp = p.impact
        a = self.audio
        a.play("crash_heavy" if imp > 12 else "crash_light", clamp(imp / 14.0, 0.4, 1.0))
        if p.last_hit == "wall" and imp < 12:
            a.play("scrape", 0.6)
        x, z = p.hit_pt
        self.particles.sparks(x, p.y, z, int(clamp(imp * 2.2, 6, 40)), 4.0 + imp * 0.4)
        if imp > 9:
            for _ in range(6):
                self.particles.smoke(x, p.y, z, p.vx * 0.3, p.vz * 0.3, 1.4)
            if self.mode:
                self.mode.do_flash((1.0, 0.15, 0.1), 0.35)

    def update_effects(self, dt, keys, enabled):
        p, m, part = self.player, self.player.model, self.particles
        if self.pi == 0:
            part.update(dt)
        self.skids.update(dt)
        a = self.audio
        fx, fz = math.sin(p.h), math.cos(p.h)
        rx, rz = -fz, fx
        speed = math.hypot(p.vx, p.vz)
        hand = bool(keys[pygame.K_SPACE]) and enabled
        skid = p.surf in ("road", "rough") and (p.drifting or p.burnout or (hand and abs(p.vf) > 8.0))
        back = -m["wb"] / 2.0
        track = m.get("trk", m["W"] / 2.0 - 0.05)
        for side in (-1, 1):
            wx = p.x + fx * back + rx * side * track
            wz = p.z + fz * back + rz * side * track
            if skid:
                self.skids.add(side, wx, wz, p.y, clamp(0.5 + p.slip * 0.1, 0.5, 1.0))
                if random.random() < (0.9 if p.burnout else 0.6):
                    part.smoke(wx, p.y, wz, p.vx, p.vz, 1.0 + (0.8 if p.burnout else 0.0))
            else:
                self.skids.lift(side)
            if p.surf in ("grass", "dirt", "sand", "meadow", "mud") and speed > 8.0 and random.random() < 0.5:
                part.dust(wx, p.y, wz, p.vx, p.vz)
            elif p.surf in ("snow", "ice") and speed > 8.0 and random.random() < 0.55:
                part.snowpuff(wx, p.y, wz, p.vx, p.vz)
        if p.boosting:                                           # nitro flames
            for side in (-1, 1):
                ex, ey, ez = self.exhaust_pos(side)
                part.flame(ex, ey, ez, -fx * 9.0 + random.uniform(-1, 1), random.uniform(-0.5, 0.8),
                           -fz * 9.0 + random.uniform(-1, 1), blue=(p.mi == 5), size=0.55)
                part.flame(ex, ey, ez, -fx * 5.0, 0.2, -fz * 5.0, blue=(p.mi == 5), size=0.4)
            if not self.prev_boost:
                a.play("nitro_start", 0.9)
                if self.mode:
                    self.mode.do_flash((0.4, 0.7, 1.0), 0.25)
        self.prev_boost = p.boosting
        if p.damage > 0.3:                                       # smoke / fire from the bonnet
            hx, hz = p.x + fx * m["L"] * 0.28, p.z + fz * m["L"] * 0.28
            if random.random() < (p.damage - 0.25) * 1.3:
                part.smoke(hx, p.y + 0.9, hz, p.vx, p.vz, 0.5 + p.damage)
            if p.damage > 0.8 and random.random() < 0.55:
                part.flame(hx, p.y + 0.8, hz, random.uniform(-0.6, 0.6), 2.0, random.uniform(-0.6, 0.6), size=0.45)
        # events from the gearbox
        for ev in p.events:
            if ev == "shift":
                a.play("shift", 0.6)
            elif ev == "backfire":
                a.play("pop", 0.8)
                for side in (-1, 1):
                    ex, ey, ez = self.exhaust_pos(side)
                    for _ in range(3):
                        part.flame(ex, ey, ez, -fx * 6.0 + random.uniform(-2, 2), random.uniform(0, 2),
                                   -fz * 6.0 + random.uniform(-2, 2), False, 0.45)
            elif ev == "bov":
                a.play("bov", 0.7)
            elif ev == "perfect":
                a.play("perfect")
                if self.mode:
                    self.mode.popup("PERFECT SHIFT!", (120, 255, 150), 46)
                    self.mode.do_flash((0.3, 1.0, 0.5), 0.25)
            elif ev == "early":
                if self.mode:
                    self.mode.popup("early shift", (200, 200, 200), 30)
            elif ev == "perfect_launch":
                a.play("perfect")
                if self.mode:
                    self.mode.popup("PERFECT LAUNCH!", (120, 255, 150), 56)
            elif ev == "wheelspin":
                if self.mode:
                    self.mode.popup("WHEELSPIN!", (255, 160, 90), 50)
        p.events = []
        if p.impact > 3.0:
            self.do_crash_fx(p)

    def update_sound(self, dt, keys, enabled):
        a, p, m = self.audio, self.player, self.player.model
        if not a.ok:
            return
        if self.state == "result":
            a.engine_select(p.mi)
            a.engine_update(p.rn, 0.0, 0.7)
            for n in ("screech", "nitro", "wind", "turbo_lo", "turbo_hi", "horn", "rain"):
                a.loop(n, 0.0)
            return
        a.engine_select(p.mi)
        a.engine_update(p.rn, p.thr, 1.0, p.shift_t > 0)
        speed = math.hypot(p.vx, p.vz)
        a.loop("wind", clamp((speed / 60.0) ** 1.5, 0.0, 1.0) * 0.6)
        hand = bool(keys[pygame.K_SPACE]) and enabled
        skid = p.surf in ("road", "rough") and (p.drifting or p.burnout or (hand and abs(p.vf) > 8.0))
        a.loop("screech", (0.75 if p.burnout else clamp((p.slip - 2.0) / 7.0 + (0.3 if hand else 0.0), 0.15, 1.0)) if skid else 0.0)
        a.loop("nitro", 0.7 if p.boosting else 0.0)
        a.loop("rain", ENV["rain"] * 0.55 if ENV["rain"] > 0.05 else 0.0)
        tb = m["turbo"]
        a.loop("turbo_lo", tb * 0.7 * clamp(p.spool * 1.5, 0.0, 1.0) * (1.0 - 0.6 * p.spool) if tb else 0.0)
        a.loop("turbo_hi", tb * 0.7 * clamp((p.spool - 0.4) * 1.8, 0.0, 1.0) if tb else 0.0)
        a.horn(bool(keys[pygame.K_h]) and enabled, p.mi)

    # ------------------------------------------------------------------ rendering
    def render(self):
        w, h = window_size()
        glViewport(0, 0, w, h)
        st = self.state
        playing = st in ("play", "result")
        HEADLIGHT["on"] = False
        apply_env(indoor=not playing)
        glClear(GL_COLOR_BUFFER_BIT | GL_DEPTH_BUFFER_BIT)
        draw_sky(w, h, live=playing)
        if st in ("menu", "levels", "stats", "settings", "players", "setup"):
            self.garage.draw(self.sel_mi, COLORS[self.sel_ci][1], self.garage_yaw, self.pop, w, h,
                             spin=self.t * 60.0, prop=self.t * 400.0, aux=0.5 - 0.5 * math.cos(self.t * 0.9))
            {"menu": self.draw_menu, "levels": self.draw_levels, "stats": self.draw_stats,
             "settings": self.draw_settings, "players": self.draw_players, "setup": self.draw_setup}[st](w, h)
        elif st == "garage":
            if self.g_stage == "pick":
                show, col = self.sel_mi, COLORS[self.sel_ci][1]
            else:
                show = self.cat_sel[CATS[self.g_cat]["key"]]
                col = COLORS[VEHICLES[show]["color"]][1]
            if not self.is_owned(show):
                col = tuple(c * 0.30 for c in col)
            self.garage.draw(show, col, self.garage_yaw, self.pop, w, h,
                             spin=self.g_spin, prop=self.g_prop, burn=self.g_rn, aux=self.g_aux)
            self.draw_garage_hud(w, h)
            if self.garage_return == "mp":
                self.draw_mp_garage_banner(w, h)
        elif self.np_run > 1:
            self.render_multi(w, h, st)
            return
        else:
            self.render_play(w, h)
            begin_2d(w, h)
            self.draw_rain(w, h)
            self.draw_play_hud(w, h)
            self.draw_damage_hud(w, h)
            if st == "result":
                self.draw_result(w, h)
            end_2d()
            return
        # toast on menu screens
        begin_2d(w, h)
        if self.toast[1] > 0:
            self.text.draw(self.toast[0], w / 2, h - 40, 34, (255, 255, 255), "c", alpha=clamp(self.toast[1], 0, 1))
        end_2d()

    def player_lights(self):
        return (daylight() < 0.45, True, False)[self.lights_mode]

    def update_headlight(self):
        p = self.player
        m = VEHICLES[p.mi]
        on = self.player_lights() and m["cat"] != "plane"
        HEADLIGHT["on"] = on
        if on:
            fx, fz = math.sin(p.h), math.cos(p.h)
            HEADLIGHT["pos"] = (p.x + fx * m["L"] * 0.5, p.y + 0.75, p.z + fz * m["L"] * 0.5)
            HEADLIGHT["dir"] = (fx, -0.10, fz)

    def render_play(self, w, h):
        self.update_headlight()
        p, cam, m, world = self.player, self.cam, self.mode, self.world
        eye, look = cam.view(p)
        set_camera(w, h, eye, look, cam.fov)
        night = 1.0 - daylight()
        if night > 0.3:
            k = clamp((night - 0.3) * 1.6, 0.0, 1.0)
            glEnable(GL_LIGHT2)
            glLightfv(GL_LIGHT2, GL_POSITION, (p.x + math.sin(p.h) * 1.5, p.y + 0.9, p.z + math.cos(p.h) * 1.5, 1.0))
            glLightfv(GL_LIGHT2, GL_SPOT_DIRECTION, (math.sin(p.h), -0.10, math.cos(p.h)))
            glLightf(GL_LIGHT2, GL_SPOT_CUTOFF, 40.0)
            glLightf(GL_LIGHT2, GL_SPOT_EXPONENT, 5.0)
            glLightf(GL_LIGHT2, GL_LINEAR_ATTENUATION, 0.012)
            glLightfv(GL_LIGHT2, GL_DIFFUSE, (1.4 * k, 1.3 * k, 1.05 * k, 1.0))
            glLightfv(GL_LIGHT2, GL_AMBIENT, (0.0, 0.0, 0.0, 1.0))
            glLightfv(GL_LIGHT2, GL_SPECULAR, (0.0, 0.0, 0.0, 1.0))
        else:
            glDisable(GL_LIGHT2)
        glEnable(GL_FOG)
        draw_clouds(eye, self.t)
        world.draw(eye, look)
        m.draw3d(eye)
        for sk in self.skid_list[:self.np_run]:
            sk.draw(eye)
        fx, fz = look[0] - eye[0], look[2] - eye[2]
        fl = math.hypot(fx, fz) or 1.0
        fx, fz = fx / fl, fz / fl
        for c in m.draw_cars():
            dx, dz = c.x - eye[0], c.z - eye[2]
            if dx * dx + dz * dz > 260.0 ** 2 or dx * fx + dz * fz < -8.0:
                continue
            place_car(c.x, getattr(c, "y", 0.0), c.z, c.h, c.mi, c.color, steer=c.steer_vis, spin=c.spin, braking=c.braking,
                      pitch=getattr(c, "pitch", 0.0), squash=getattr(c, "squash", 0.0))
        if self.np_run > 1 and getattr(m, "show_players", False):
            for j in range(self.np_run):
                q = self.pool[j]
                if j != self.pi:
                    place_car(q.x, q.y, q.z, q.h, q.mi, dmg_color(q.color, q.damage), steer=q.steer, spin=q.spin,
                              braking=q.braking, roll=q.roll + q.crush_roll + q.air_roll, pitch=q.pitch + q.crush_pitch + q.air_pitch, prop=q.prop,
                              burn=1.0 if q.boosting else q.thr)
        if cam.mode != 3:
            place_car(p.x, p.y, p.z, p.h, p.mi, dmg_color(p.color, p.damage), lights=self.player_lights(), steer=p.steer, spin=p.spin,
                      braking=p.braking, roll=p.roll + p.crush_roll + p.air_roll, pitch=p.pitch + p.crush_pitch + p.air_pitch + (getattr(p, "slope_deg", 0.0) if world.kind == "terrain" else 0.0), prop=p.prop,
                      burn=1.0 if p.boosting else p.thr)
        self.particles.draw()

    # ------------------------------------------------------------------ 2D screens
    def draw_button(self, rect, label, selected, alpha=1.0, size=34, xoff=0.0):
        x, y, bw, bh = rect
        x += xoff
        if selected:
            rect2d(x, y, bw, bh, (1.0, 0.75, 0.15, 0.95 * alpha))
            col = (25, 25, 25)
        else:
            rect2d(x, y, bw, bh, (0.04, 0.05, 0.08, 0.70 * alpha))
            frame2d(x, y, bw, bh, (1, 1, 1, 0.25 * alpha), 1.5)
            col = (235, 235, 235)
        _, _, th = self.text._get(label, size)
        self.text.draw(label, x + bw / 2, y + (bh - th) / 2, size, col, "c", shadow=not selected, alpha=alpha)

    def draw_menu(self, w, h):
        t = self.text
        begin_2d(w, h)
        glBegin(GL_QUADS)
        glColor4f(0, 0, 0, 0.88); glVertex2f(0, 0)
        glColor4f(0, 0, 0, 0.0); glVertex2f(w * 0.62, 0)
        glColor4f(0, 0, 0, 0.0); glVertex2f(w * 0.62, h)
        glColor4f(0, 0, 0, 0.88); glVertex2f(0, h)
        glEnd()
        slide = clamp(self.ui_t * 2.2, 0, 1)
        slide = 1 - (1 - slide) ** 3
        t.draw("CITY DRIVE", 60 - 300 * (1 - slide), 40, 100, (255, 210, 60))
        t.draw("3 D", 64 - 300 * (1 - slide), 118, 64, (255, 255, 255))
        for i, r in enumerate(self.menu_rects(w, h)):
            label = MENU_ITEMS[i][0]
            if MENU_ITEMS[i][1] == "sound":
                label = "SOUND: OFF" if self.audio.muted or not self.audio.ok else "SOUND: ON"
            elif MENU_ITEMS[i][1] == "players":
                label = "PLAYERS: %d" % self.nplayers
            k = clamp(self.ui_t * 2.5 - i * 0.12, 0, 1)
            k = 1 - (1 - k) ** 3
            pulse = 6 * math.sin(self.t * 5) if i == self.menu_sel else 0
            self.draw_button(r, label, i == self.menu_sel, k, int(32 * min(1.0, r[3] / 52.0)), -380 * (1 - k) + pulse)
        t.draw(MENU_ITEMS[self.menu_sel][2], 60, h - 70, 26, (230, 230, 230))
        if self.nplayers > 1:
            vs = "   ".join("P%d: %s" % (i + 1, VEHICLES[sel[0]]["name"]) for i, sel in enumerate(self.pl_sel) if sel)
            t.draw("Multiplayer (%d)   %s" % (self.nplayers, vs), 60, h - 36, 22, (170, 200, 170))
        else:
            t.draw("Mouse or W/S + Enter      M = mute      Vehicle: %s" % VEHICLES[self.sel_mi]["name"],
                   60, h - 36, 22, (170, 170, 170))
        t.draw("Coins: %d" % self.save.get("coins", 0), w - 30, h - 36, 24, (255, 215, 90), "r")
        end_2d()


    # ---- road trip progress: stars, unlocked landscapes, daily challenge, ghosts ----
    def unlocked(self, key):
        return (LANDSCAPE_PRICE.get(key, 0) == 0 or key in self.save["road"]["unlocked"]
                or (self.daily is not None and self.daily["scen"] == key))

    def buy_landscape(self, key):
        price = LANDSCAPE_PRICE[key]
        coins = self.save.get("coins", 0)
        if coins >= price:
            self.save["coins"] = coins - price
            self.save["road"]["unlocked"].append(key)
            write_save(self.save)
            self.audio.play("fanfare", 0.6)
            self.say("%s unlocked!" % THEMES[key]["name"])
        else:
            self.audio.play("fail", 0.5)
            self.say("Need %d more coins to unlock %s" % (price - coins, THEMES[key]["name"]))

    def road_stars(self, key, style):
        return self.save["road"]["stars"].get("%s:%s" % (key, style), 0)

    def road_total_stars(self):
        return sum(self.save["road"]["stars"].values())

    def road_result(self, style, value):
        """Record a finished road-trip run: stars for this landscape + style, daily challenge, returns (stars, result lines)."""
        key, rd = self.scenery, self.save["road"]
        stars = road_star_count(style, value)
        k = "%s:%s" % (key, style)
        old = rd["stars"].get(k, 0)
        lines = []
        if stars > old:
            rd["stars"][k] = stars
            lines.append("NEW BEST: %d / 3 STARS" % stars)
        else:
            lines.append("Stars  %d / 3     (best %d)" % (stars, old))
        d = self.daily
        if d and d["style"] == style and d["scen"] == key:
            ok = value is not None and (value <= d["target"] if style == 2 else value >= d["target"])
            dd = rd["daily"]
            if ok and dd.get("done") != d["date"]:
                yday = (datetime.date.fromisoformat(d["date"]) - datetime.timedelta(days=1)).isoformat()
                dd["streak"] = dd.get("streak", 0) + 1 if dd.get("last") == yday else 1
                dd["done"] = dd["last"] = d["date"]
                bonus = d["reward"] + 25 * min(dd["streak"] - 1, 6)
                self.save["coins"] = self.save.get("coins", 0) + bonus
                lines.append("DAILY CHALLENGE COMPLETE!  +%d coins  (streak %d)" % (bonus, dd["streak"]))
            elif dd.get("done") == d["date"]:
                lines.append("Daily challenge already completed today")
            else:
                lines.append("Daily target missed:  " + d["text"])
        write_save(self.save)
        return stars, lines

    def save_ghost(self, t, path, mi):
        gh = self.save["road"]["ghosts"]
        old = gh.get(self.scenery)
        if len(path) > 4 and (old is None or t < old["t"]):
            gh[self.scenery] = dict(t=round(t, 2), mi=mi, path=path)
            write_save(self.save)
            return True
        return False

    def apply_weather(self, mode):
        ENV["mode"] = mode
        if mode != "auto":
            ENV["rain"] = 1.0 if mode == "rain" else 0.0
            ENV["snow"] = 1.0 if mode == "snow" else 0.0
            ENV["fog"] = 1.0 if mode == "fog" else 0.0
            ENV["wet"] = mode in ("rain", "snow")
            ENV["ice"] = mode == "snow"

    def start_daily(self):
        if self.nplayers > 1:
            self.say("Daily challenge is single-player: set PLAYERS to 1")
            return
        ch = daily_challenge()
        self.daily = ch
        self.scenery = ch["scen"]
        self.apply_weather(ch["weather"])
        ENV["tod"] = TIME_MARKS[ch["tod"]]
        self.start(self.terrain_factory(ch["style"]))

    # ---- ride setup: scenery / drive style / weather / time of day, asked before a mode starts ----
    def terrain_factory(self, style):
        if self.nplayers > 1:
            return lambda: MPRoadTripMode(self, style % 3)
        cls = (TerrainMode, HillRaceMode, HillClimbMode)[style % 3]
        return lambda: cls(self)

    def begin(self, factory):
        self.daily = None
        terrain = self._act in ("terrain", "monster", "stunts")
        if not SETTINGS["ask"]:
            self.scenery = SCENERY_KEYS[SETTINGS["scen"] % len(SCENERY_KEYS)]
            if not self.unlocked(self.scenery):
                self.scenery = "mountain"
            self.start(self.terrain_factory(SETTINGS["style"]) if self._act == "terrain" else factory)
            return
        self.su_factory, self.su_terrain, self.su_kind = factory, terrain, self._act
        self.su_title = next((m[0] for m in MENU_ITEMS if m[1] == self._act), "RIDE")
        self.su_vals = {"scen": SETTINGS["scen"] % len(SCENERY_KEYS), "style": SETTINGS["style"] % 3,
                        "side": SETTINGS["side"], "wx": WEATHER_MODES.index(ENV["mode"]), "tod": 0}
        self.su_rows = ((["scen", "style"] if self._act == "terrain" else ["scen"]) if terrain else []) + ["side", "wx", "tod", "go"]
        self.su_sel = 0
        self.go("setup")

    def su_locked(self):
        return self.su_terrain and not self.unlocked(SCENERY_KEYS[self.su_vals["scen"]])

    def setup_go(self):
        if self.su_locked():
            key = SCENERY_KEYS[self.su_vals["scen"]]
            self.audio.play("fail", 0.5)
            self.say("%s is locked: select the ROAD row and press Enter to unlock (%d coins)" % (THEMES[key]["name"], LANDSCAPE_PRICE[key]))
            return
        v = self.su_vals
        factory = self.su_factory
        if self.su_terrain:
            SETTINGS["scen"], SETTINGS["style"] = v["scen"], v["style"]
            self.scenery = SCENERY_KEYS[v["scen"]]
            if self.su_kind == "terrain":
                factory = self.terrain_factory(v["style"])
        SETTINGS["side"] = v["side"]
        set_traffic_side(v["side"])
        ENV["mode"] = WEATHER_MODES[v["wx"]]
        if ENV["mode"] != "auto":                               # chosen weather is there from the first second
            ENV["rain"] = 1.0 if ENV["mode"] == "rain" else 0.0
            ENV["snow"] = 1.0 if ENV["mode"] == "snow" else 0.0
            ENV["fog"] = 1.0 if ENV["mode"] == "fog" else 0.0
            ENV["wet"] = ENV["mode"] in ("rain", "snow")
            ENV["ice"] = ENV["mode"] == "snow"
        if TIME_MARKS[v["tod"]] is not None:
            ENV["tod"] = TIME_MARKS[v["tod"]]
        self.save["settings"] = dict(SETTINGS, weather=ENV["mode"])
        write_save(self.save)
        self.start(factory)

    def setup_change(self, d):
        row = self.su_rows[self.su_sel]
        v = self.su_vals
        if row == "scen":
            v["scen"] = (v["scen"] + d) % len(SCENERY_KEYS)
            v["wx"] = WEATHER_MODES.index(THEMES[SCENERY_KEYS[v["scen"]]]["weather"])   # sensible default for the scenery
        elif row == "style":
            v["style"] = (v["style"] + d) % 3
        elif row == "side":
            v["side"] ^= 1
        elif row == "wx":
            v["wx"] = (v["wx"] + d) % len(WEATHER_MODES)
        elif row == "tod":
            v["tod"] = (v["tod"] + d) % len(TIME_NAMES)
        self.audio.play("ui_move", 0.7)

    def key_setup(self, k):
        n = len(self.su_rows)
        if k in (pygame.K_DOWN, pygame.K_s):
            self.su_sel = (self.su_sel + 1) % n
            self.audio.play("ui_move", 0.6)
        elif k in (pygame.K_UP, pygame.K_w):
            self.su_sel = (self.su_sel - 1) % n
            self.audio.play("ui_move", 0.6)
        elif k in (pygame.K_LEFT, pygame.K_a):
            self.setup_change(-1)
        elif k in (pygame.K_RIGHT, pygame.K_d):
            self.setup_change(1)
        elif k in (pygame.K_RETURN, pygame.K_KP_ENTER, pygame.K_SPACE):
            if self.su_locked() and self.su_rows[self.su_sel] == "scen":
                self.buy_landscape(SCENERY_KEYS[self.su_vals["scen"]])
            else:
                self.setup_go()
        elif k in (pygame.K_ESCAPE, pygame.K_BACKSPACE):
            self.audio.play("ui_back")
            self.go("menu")

    def su_rects(self, w, h):
        return [(w / 2 - 360, 186 + i * 62, 720, 50) for i in range(len(self.su_rows))]

    def draw_setup(self, w, h):
        t = self.text
        begin_2d(w, h)
        rect2d(0, 0, w, h, (0, 0, 0, 0.78))
        t.draw(self.su_title, w / 2, 36, 70, (255, 210, 60), "c")
        t.draw("Choose your road, weather and time of day", w / 2, 118, 28, (210, 210, 215), "c")
        for i, r in enumerate(self.su_rects(w, h)):
            sel = i == self.su_sel
            row = self.su_rows[i]
            rect2d(r[0], r[1], r[2], r[3], (1.0, 0.8, 0.2, 0.28) if sel else (1, 1, 1, 0.08))
            if row == "go":
                t.draw("START", w / 2, r[1] + 6, 38, (120, 255, 150) if sel else (190, 220, 195), "c")
                continue
            label, val = {"scen": ("ROAD / SCENERY", "%s  (%d/%d)%s" % (THEMES[SCENERY_KEYS[self.su_vals["scen"]]]["name"], self.su_vals["scen"] + 1, len(SCENERY_KEYS),
                                                 "   LOCKED - %d coins" % LANDSCAPE_PRICE[SCENERY_KEYS[self.su_vals["scen"]]] if self.su_locked() else "")),
                          "style": ("DRIVE STYLE", DRIVE_STYLES[self.su_vals["style"]]),
                          "side": ("TRAFFIC", "LEFT-HAND  (drive on left)" if self.su_vals["side"] else "RIGHT-HAND  (drive on right)"),
                          "wx": ("WEATHER", WEATHER_NAMES[WEATHER_MODES[self.su_vals["wx"]]]),
                          "tod": ("TIME OF DAY", TIME_NAMES[self.su_vals["tod"]])}[row]
            t.draw(label, r[0] + 24, r[1] + 10, 32, (255, 255, 255) if sel else (200, 200, 205))
            t.draw(("<  %s  >" if sel else "%s") % val, r[0] + r[2] - 24, r[1] + 10, 32, (255, 215, 90) if sel else (170, 170, 175), "r")
        if self.su_terrain:
            key = SCENERY_KEYS[self.su_vals["scen"]]
            skey = self.su_vals["style"] if self.su_kind == "terrain" else self.su_kind
            st = self.road_stars(key, skey)
            t.draw("Your best here:  %s      Total stars  %d      Coins  %d" % (" ".join(["*"] * st + ["-"] * (3 - st)), self.road_total_stars(),
                                                                               self.save.get("coins", 0)), w / 2, 150, 22, (255, 225, 90), "c")
            if self.su_locked():
                t.draw("LOCKED.  Select the ROAD row and press Enter to unlock it for %d coins." % LANDSCAPE_PRICE[key], w / 2, h - 132, 24, (255, 140, 110), "c")
            else:
                t.draw(THEMES[key]["desc"], w / 2, h - 132, 24, (190, 225, 255), "c")
            t.draw(DRIVE_DESC[self.su_vals["style"]] if self.su_kind == "terrain" else MODE_DESC[self.su_kind], w / 2, h - 98, 24, (255, 225, 160), "c")
        else:
            t.draw("This mode is set in the city; weather and time of day can still be chosen.", w / 2, h - 110, 24, (170, 170, 175), "c")
        t.draw("Up / Down select      Left / Right change      Enter start      Esc back", w / 2, h - 56, 24, (170, 170, 175), "c")
        end_2d()

    # ---- settings screen ----
    SET_ITEMS = ("VOLUME", "WEATHER", "TIME OF DAY", "SPEED LINES", "MINIMAP", "POLICE DIFFICULTY", "SPLIT SCREEN", "SCENERY (road trip)", "ASK BEFORE EACH MODE", "DRIVE STYLE (road trip)", "TRAFFIC SIDE")

    def set_text(self, i):
        S = SETTINGS
        if i == 0:
            return "%d%%" % (S["vol"] * 10)
        if i == 1:
            return WEATHER_SET_NAMES[ENV["mode"]]
        if i == 2:
            return TFLOW_NAMES[S["tflow"]]
        if i == 3:
            return "ON" if S["lines"] else "OFF"
        if i == 4:
            return "ON" if S["minimap"] else "OFF"
        if i == 5:
            return POLICE_NAMES[S["police"]]
        if i == 6:
            return "VERTICAL  (side by side)" if S["split"] == 0 else "HORIZONTAL  (stacked)"
        if i == 7:
            return THEMES[SCENERY_KEYS[S["scen"] % len(SCENERY_KEYS)]]["name"]
        if i == 8:
            return "ON" if S["ask"] else "OFF"
        if i == 9:
            return DRIVE_STYLES[S["style"] % 3]
        return "LEFT-HAND  (drive on left)" if S["side"] else "RIGHT-HAND  (drive on right)"

    def set_change(self, i, d):
        S = SETTINGS
        if i == 0:
            S["vol"] = int(clamp(S["vol"] + d, 0, 10))
            self.audio.master = 0.095 * S["vol"]
        elif i == 1:
            ENV["mode"] = WEATHER_MODES[(WEATHER_MODES.index(ENV["mode"]) + d) % len(WEATHER_MODES)]
        elif i == 2:
            S["tflow"] = (S["tflow"] + d) % 3
        elif i == 3:
            S["lines"] ^= 1
        elif i == 4:
            S["minimap"] ^= 1
        elif i == 5:
            S["police"] = (S["police"] + d) % 3
        elif i == 6:
            S["split"] ^= 1
        elif i == 7:
            S["scen"] = (S["scen"] % len(SCENERY_KEYS) + d) % len(SCENERY_KEYS)
        elif i == 8:
            S["ask"] ^= 1
        elif i == 9:
            S["style"] = (S["style"] + d) % 3
        else:
            S["side"] ^= 1
            set_traffic_side(S["side"])
        self.save["settings"] = dict(S, weather=ENV["mode"])
        write_save(self.save)
        self.audio.play("ui_move", 0.7)

    def set_rects(self, w, h):
        return [(w / 2 - 360, 126 + i * 50, 720, 44) for i in range(len(self.SET_ITEMS))]

    def key_settings(self, k):
        n = len(self.SET_ITEMS)
        if k in (pygame.K_DOWN, pygame.K_s):
            self.set_sel = (self.set_sel + 1) % n
            self.audio.play("ui_move", 0.6)
        elif k in (pygame.K_UP, pygame.K_w):
            self.set_sel = (self.set_sel - 1) % n
            self.audio.play("ui_move", 0.6)
        elif k in (pygame.K_LEFT, pygame.K_a):
            self.set_change(self.set_sel, -1)
        elif k in (pygame.K_RIGHT, pygame.K_d, pygame.K_RETURN, pygame.K_KP_ENTER, pygame.K_SPACE):
            self.set_change(self.set_sel, 1)
        elif k in (pygame.K_ESCAPE, pygame.K_BACKSPACE):
            self.audio.play("ui_back")
            self.go("menu")

    def draw_settings(self, w, h):
        t = self.text
        begin_2d(w, h)
        rect2d(0, 0, w, h, (0, 0, 0, 0.78))
        t.draw("SETTINGS", w / 2, 40, 70, (255, 210, 60), "c")
        for i, r in enumerate(self.set_rects(w, h)):
            sel = i == self.set_sel
            rect2d(r[0], r[1], r[2], r[3], (1.0, 0.8, 0.2, 0.28) if sel else (1, 1, 1, 0.08))
            t.draw(self.SET_ITEMS[i], r[0] + 24, r[1] + 10, 32, (255, 255, 255) if sel else (200, 200, 205))
            t.draw(("<  %s  >" if sel else "%s") % self.set_text(i), r[0] + r[2] - 24, r[1] + 10, 32,
                   (255, 215, 90) if sel else (170, 170, 175), "r")
        t.draw("UP / DOWN: choose      LEFT / RIGHT: change      ESC: back", w / 2, h - 50, 26, (255, 210, 60), "c")
        end_2d()

    def key_stats(self, k):
        if k in (pygame.K_ESCAPE, pygame.K_RETURN, pygame.K_SPACE, pygame.K_BACKSPACE):
            self.audio.play("ui_back")
            self.go("menu")

    def draw_stats(self, w, h):
        t = self.text
        st = self.save["stats"]
        begin_2d(w, h)
        rect2d(0, 0, w, h, (0, 0, 0, 0.78))
        t.draw("YOUR STATS", w / 2, 24, 70, (255, 210, 60), "c")
        hrs = st["time"] / 3600.0
        mins = (st["time"] % 3600) / 60.0
        ct = st.get("cat_time", {})
        tot = sum(ct.values()) or 1.0
        fav = max(ct, key=ct.get) if ct else "-"
        rows = [
            ("Distance driven", "%.1f km" % (st["dist"] / 1000.0)),
            ("Time played", "%d h %02d min" % (int(hrs), int(mins))),
            ("Top speed", "%d km/h" % int(st["top"])),
            ("Races / wins", "%d / %d" % (st["races"], st["wins"])),
            ("Coins earned from wins", "%d" % st["earned"]),
            ("Coins in wallet", "%d" % self.save.get("coins", 0)),
            ("Crashes", "%d" % st["crashes"]),
            ("Time in the air", "%d s" % int(st["air"])),
            ("Deliveries / cops taken down", "%d / %d" % (st.get("deliveries", 0), st.get("takedowns", 0))),
            ("Vehicles owned", "%d / %d" % (len(self.save["owned"]), len(VEHICLES))),
            ("Stars", "%d / 150" % sum(self.save["stars"].values())),
        ]
        y = 120
        for name, val in rows:
            t.draw(name, w / 2 - 20, y, 30, (225, 225, 225), "r")
            t.draw(val, w / 2 + 20, y, 30, (255, 215, 90))
            y += 42
        if ct:
            t.draw("Favourite type: %s  (%d%%)" % (fav.upper(), 100 * ct[fav] / tot), w / 2, y + 12, 30, (170, 220, 255), "c")
        t.draw("ESC / ENTER: back", w / 2, h - 40, 26, (255, 210, 60), "c")
        end_2d()

    def draw_levels(self, w, h):
        t = self.text
        begin_2d(w, h)
        rect2d(0, 0, w, h, (0, 0, 0, 0.72))
        t.draw("STORY MODE", w / 2, 18, 62, (255, 210, 60), "c")
        total = sum(self.save["stars"].values())
        t.draw("Stars  %d / 150" % total, w - 30, 30, 32, (255, 230, 120), "r")
        for i, r in enumerate(self.level_rects(w, h)):
            lv = LEVELS[i]
            n = lv["n"]
            unlocked = self.level_unlocked(n)
            stars = self.level_stars(n)
            x, y, bw, bh = r
            sel = i == self.level_sel
            if not unlocked:
                col = (0.12, 0.13, 0.16, 0.9)
            elif stars:
                col = (0.10, 0.35, 0.20, 0.92)
            else:
                col = (0.10, 0.22, 0.40, 0.92)
            rect2d(x, y, bw, bh, col)
            tc = TYPE_COLORS[lv["type"]]
            rect2d(x, y, bw, 6, (tc[0], tc[1], tc[2], 1.0 if unlocked else 0.3))
            if lv["boss"]:
                frame2d(x, y, bw, bh, (1.0, 0.8, 0.2, 1.0), 3)
            if sel:
                frame2d(x - 2, y - 2, bw + 4, bh + 4, (1, 1, 1, 1), 3)
            t.draw(str(n) if unlocked else "?", x + bw / 2, y + bh * 0.22, int(bh * 0.5),
                   (255, 255, 255) if unlocked else (110, 110, 120), "c")
            for k in range(3):
                star2d(x + bw / 2 + (k - 1) * bw * 0.26, y + bh * 0.82, bw * 0.10,
                       (1.0, 0.85, 0.2, 1.0) if k < stars else (1, 1, 1, 0.18))
        lv = LEVELS[self.level_sel]
        rect2d(40, h - 190, w - 80, 150, (0, 0, 0, 0.6))
        tc = TYPE_COLORS[lv["type"]]
        rect2d(40, h - 190, 8, 150, (tc[0], tc[1], tc[2], 1))
        t.draw("Level %d  -  %s" % (lv["n"], lv["name"]), 66, h - 178, 44, (255, 255, 255))
        diff = ["EASY", "NORMAL", "HARD", "EXPERT", "INSANE"][min(4, int(lv["d"] * 5))]
        t.draw("Difficulty: " + diff, w - 60, h - 172, 30, (255, 200, 100), "r")
        t.draw(lv["desc"], 66, h - 124, 28, (225, 225, 225))
        if not self.level_unlocked(lv["n"]):
            t.draw("LOCKED - finish level %d first" % (lv["n"] - 1), 66, h - 82, 28, (255, 120, 100))
        else:
            t.draw("Click or ENTER to start      ESC: back      Vehicle: %s" % VEHICLES[self.sel_mi]["name"], 66, h - 82, 26,
                   (170, 210, 255))
        if self.toast[1] > 0:
            t.draw(self.toast[0], w / 2, 90, 32, (255, 255, 255), "c", alpha=clamp(self.toast[1], 0, 1))
        end_2d()

    def draw_garage_hud(self, w, h):
        t = self.text
        begin_2d(w, h)
        rect2d(0, 0, w, 90, (0, 0, 0, 0.45))
        t.draw("GARAGE", w / 2, 16, 64, (255, 255, 255), "c")
        if self.g_stage == "cat":
            rect2d(0, h - 300, w, 300, (0, 0, 0, 0.42))
            t.draw("CHOOSE A VEHICLE TYPE", w / 2, 100, 34, (255, 210, 60), "c")
            for i, r in enumerate(self.cat_rects(w, h)):
                c = CATS[i]
                sel = i == self.g_cat
                x, y, bw, bh = r
                if sel:
                    y -= 10
                    rect2d(x, y, bw, bh, (1.0, 0.75, 0.15, 0.96))
                    col, sub = (25, 25, 25), (60, 50, 20)
                else:
                    rect2d(x, y, bw, bh, (0.04, 0.05, 0.08, 0.78))
                    frame2d(x, y, bw, bh, (1, 1, 1, 0.28), 1.5)
                    col, sub = (240, 240, 240), (170, 170, 175)
                t.draw(c["name"], x + bw / 2, y + 22, 52 if c["key"] != "plane" else 44, col, "c", shadow=not sel)
                t.draw("7 " + c["plural"], x + bw / 2, y + 88, 26, sub, "c", shadow=False)
                vm = VEHICLES[self.cat_sel[c["key"]]]
                t.draw("Last: " + vm["name"], x + bw / 2, y + 140, 22, sub, "c", shadow=False)
            c = CATS[self.g_cat]
            t.draw(c["tip"], w / 2, h - 52, 24, (230, 230, 230), "c")
            t.draw("LEFT / RIGHT: choose type      ENTER or CLICK: open      ESC: back", w / 2, h - 22, 22, (255, 210, 60), "c")
            end_2d()
            return
        m = VEHICLES[self.sel_mi]
        c = CATS[self.g_cat]
        for i, r in enumerate(self.tab_rects(w, h)):
            sel = i == self.g_cat
            rect2d(r[0], r[1], r[2], r[3], (1.0, 0.75, 0.15, 0.95) if sel else (0, 0, 0, 0.55))
            t.draw(CATS[i]["name"], r[0] + r[2] / 2, r[1] + 6, 26, (25, 25, 25) if sel else (225, 225, 225), "c", shadow=not sel)
        lst = CAT_INDEX[c["key"]]
        rect2d(0, h - 270, w, 270, (0, 0, 0, 0.40))
        t.draw(m["name"], w / 2, h - 258, 72, (255, 210, 60), "c")
        t.draw("%s      Colour: %s      (%d / %d)" % (m["label"], COLORS[self.sel_ci][0], lst.index(self.sel_mi) + 1, len(lst)),
               w / 2, h - 190, 28, (235, 235, 235), "c")
        glColor4f(1, 1, 1, 0.85)
        glBegin(GL_TRIANGLES)
        glVertex2f(70, h / 2 - 5); glVertex2f(110, h / 2 - 40); glVertex2f(110, h / 2 + 30)
        glVertex2f(w - 70, h / 2 - 5); glVertex2f(w - 110, h / 2 - 40); glVertex2f(w - 110, h / 2 + 30)
        glEnd()
        if c["key"] == "plane":
            names = ("TOP SPEED", "THRUST", "AGILITY", "BRAKES")
        else:
            names = ("TOP SPEED", "ACCELERATION", "HANDLING", "BRAKES")
        tm = tuned_model(self.sel_mi, wet=False)
        stats = [(names[0], tm["vmax"] / c["sref"], "%d km/h" % int(tm["vmax"] * 3.6)),
                 (names[1], tm["accel"] / c["aref"], ""),
                 (names[2], tm["steer"] * tm["grip"] / (1.15 * 8.5), ""),
                 (names[3], tm["brake"] / 36.0, "")]
        for i, (name, val, extra) in enumerate(stats):
            yy = 150 + i * 52
            t.draw(name, 40, yy, 24, (220, 220, 220))
            rect2d(40, yy + 24, 260, 12, (1, 1, 1, 0.18))
            rect2d(40, yy + 24, 260 * clamp(val, 0, 1), 12, (1.0, 0.75, 0.15, 1.0))
            if extra:
                t.draw(extra, 310, yy + 20, 22, (255, 210, 60))
        t.draw("ENGINE", w - 40, 150, 24, (220, 220, 220), "r")
        rect2d(w - 300, 178, 260, 12, (1, 1, 1, 0.18))
        rect2d(w - 300, 178, 260 * clamp(self.g_rn, 0, 1), 12, (0.3, 0.9, 1.0, 1.0))
        for i, (r, (_, col)) in enumerate(zip(self.swatch_rects(w, h), COLORS)):
            rect2d(r[0], r[1], r[2], r[3], (col[0], col[1], col[2], 1.0))
            if i == self.sel_ci:
                frame2d(r[0] - 3, r[1] - 3, r[2] + 6, r[3] + 6, (1, 1, 1, 1), 3)
        t.draw("LEFT / RIGHT: vehicle    UP / DOWN: colour    TAB: type    HOLD R: rev engine    HOLD H: horn",
               w / 2, h - 82, 24, (230, 230, 230), "c")
        owned = self.is_owned(self.sel_mi)
        if owned:
            t.draw("ENTER: select      1 / 2 / 3: upgrade      ESC: back to types", w / 2, h - 46, 26, (255, 210, 60), "c")
        else:
            pr = veh_price(self.sel_mi)
            ok = self.save.get("coins", 0) >= pr
            rect2d(w / 2 - 230, h - 360, 460, 56, (0.5, 0.05, 0.05, 0.85) if not ok else (0.1, 0.45, 0.15, 0.85))
            t.draw(("LOCKED  -  %d coins  -  ENTER to buy" if ok else "LOCKED  -  %d coins  (not enough)") % pr,
                   w / 2, h - 350, 28, (255, 255, 255), "c")
            t.draw("ENTER: buy      ESC: back to types", w / 2, h - 46, 26, (255, 210, 60), "c")
        t.draw("Coins: %d" % self.save.get("coins", 0), w - 30, 100, 30, (255, 215, 90), "r")
        lv = self.save["upg"].get(str(self.sel_mi), [0, 0, 0]) if owned else [0, 0, 0]
        for i, nm in enumerate(("1  ENGINE", "2  TYRES", "3  NITRO")):
            yy = 236 + i * 46
            t.draw(nm, w - 300, yy, 24, (220, 220, 220) if owned else (120, 120, 125))
            for j in range(3):
                rect2d(w - 170 + j * 26, yy + 6, 20, 16, (1.0, 0.75, 0.15, 1.0) if j < lv[i] else (1, 1, 1, 0.18))
            cost = ("%d" % upg_cost(self.sel_mi, lv[i])) if (owned and lv[i] < 3) else ("MAX" if owned else "")
            t.draw(cost, w - 40, yy, 22, (255, 215, 90), "r")
        if self.toast[1] > 0:
            t.draw(self.toast[0], w / 2, h - 410, 34, (255, 255, 255), "c", alpha=clamp(self.toast[1], 0, 1))
        t.draw(c["tip"], w / 2, 146, 22, (200, 220, 255), "c")
        if not self.audio.ok:
            t.draw("(sound unavailable on this computer)", w / 2, 190, 22, (255, 140, 120), "c")
        end_2d()

    # ------------------------------------------------------------------ in-game HUD
    def draw_compass(self, cx, cy, r, p):
        """Compass: rotating N/E/S/W dial with the heading, plus an arrow to the road when you are off it."""
        t = self.text
        hd = math.degrees(p.h)
        glColor4f(0.0, 0.0, 0.0, 0.55)
        glBegin(GL_TRIANGLE_FAN)
        glVertex2f(cx, cy)
        for i in range(25):
            a = i * math.pi * 2 / 24
            glVertex2f(cx + math.cos(a) * r, cy + math.sin(a) * r)
        glEnd()
        glColor4f(1, 1, 1, 0.8)
        glLineWidth(2.0)
        glBegin(GL_LINE_LOOP)
        for i in range(24):
            a = i * math.pi * 2 / 24
            glVertex2f(cx + math.cos(a) * r, cy + math.sin(a) * r)
        glEnd()
        glLineWidth(1.0)
        for lab, brg, col in (("N", 0, (255, 80, 70)), ("E", 90, (255, 255, 255)), ("S", 180, (255, 255, 255)), ("W", 270, (255, 255, 255))):
            th = math.radians(brg + hd)                    # facing north = up, east is to the right
            t.draw(lab, cx + math.sin(th) * (r - 13), cy - math.cos(th) * (r - 13) - 11, 22, col, "c")
        rect2d(cx - 1.5, cy - r - 2, 3, 9, (1, 1, 1, 0.9))     # the vehicle's heading mark
        bearing = int((-hd) % 360)
        names = ("N", "NE", "E", "SE", "S", "SW", "W", "NW")
        t.draw("%s %03d" % (names[int(((bearing + 22.5) % 360) // 45)], bearing), cx, cy - 11, 20, (255, 235, 140), "c")
        if self.world.kind == "terrain" and not _TH.get("buildings"):
            o = (p.x - t_cx(p.z)) / t_s(p.z)
            if abs(o) > T_HW:                              # off the road: point back to it
                best, bd = None, 1e9
                for k in range(-12, 13):
                    zz = p.z + k * 8.0
                    rx = t_cx(zz)
                    dd = math.hypot(rx - p.x, zz - p.z)
                    if dd < bd:
                        best, bd = (rx, zz), dd
                rel = math.atan2(best[0] - p.x, best[1] - p.z) - p.h
                th = -rel
                ax, ay = cx + math.sin(th) * (r + 16), cy - math.cos(th) * (r + 16)
                glColor4f(1.0, 0.85, 0.1, 1.0)
                glBegin(GL_TRIANGLES)
                glVertex2f(ax + math.sin(th) * 11, ay - math.cos(th) * 11)
                glVertex2f(ax - math.cos(th) * 8 - math.sin(th) * 6, ay - math.sin(th) * 8 + math.cos(th) * 6)
                glVertex2f(ax + math.cos(th) * 8 - math.sin(th) * 6, ay + math.sin(th) * 8 + math.cos(th) * 6)
                glEnd()
                t.draw("ROAD  %d m" % max(0, bd - T_HW), cx, cy + r + 30, 20, (255, 225, 90), "c")

    def draw_minimap_terrain(self, w, h):
        p, m, world = self.player, self.mode, self.world
        size, x0, y0 = 190, 18, 18
        scale = size / 360.0
        cx, cy = x0 + size / 2.0, y0 + size / 2.0
        rect2d(x0 - 4, y0 - 4, size + 8, size + 8, (0, 0, 0, 0.55))
        cache = self._tmini.get(self.pi)
        if cache is None or math.hypot(cache[0] - p.x, cache[1] - p.z) > 20.0 or cache[3] is not _TH:
            gx0, gz0 = round(p.x / 30.0) * 30.0, round(p.z / 30.0) * 30.0
            cells = []
            for ix in range(-6, 7):
                for iz in range(-6, 7):
                    x, z = gx0 + ix * 30.0, gz0 + iz * 30.0
                    o = (x - t_cx(z)) / t_s(z)
                    rise = t_rise(o, z)
                    if _TH.get("water") and rise < _TH.get("water_lvl", -2.6) and abs(o) > 9.0:
                        col = _TH.get("water_col", (0.12, 0.42, 0.62))[:3]
                    else:
                        col = t_color(rise, o, z)
                        k = 0.8 + 0.25 * clamp(rise / 60.0, 0.0, 1.0)
                        col = (col[0] * k, col[1] * k, col[2] * k)
                    cells.append((x, z, col))
            cache = (p.x, p.z, cells, _TH)
            self._tmini[self.pi] = cache
        mx, my, ms, mvh = self.vp_map if self.vp_map else (0, 0, 1.0, h)
        glEnable(GL_SCISSOR_TEST)
        glScissor(int(mx + x0 * ms), int(my + (mvh - y0 - size) * ms), int(size * ms) + 1, int(size * ms) + 1)
        rect2d(x0, y0, size, size, (0.08, 0.10, 0.12, 1.0))
        glPushMatrix()
        glTranslatef(cx, cy, 0)
        glRotatef(math.degrees(p.h) + 180.0, 0, 0, 1)
        glScalef(scale, scale, 1)
        glTranslatef(-p.x, -p.z, 0)
        glBegin(GL_QUADS)                                           # ground: meadows, rock, snow, water
        for (x, z, col) in cache[2]:
            glColor3f(*col)
            glVertex2f(x - 15.5, z - 15.5); glVertex2f(x + 15.5, z - 15.5)
            glVertex2f(x + 15.5, z + 15.5); glVertex2f(x - 15.5, z + 15.5)
        glEnd()
        glBegin(GL_QUAD_STRIP)                                      # the road, coloured by surface
        zs = p.z - 200.0
        while zs <= p.z + 200.0:
            sect = t_sect(zs)
            glColor3f(*{"tar": (0.30, 0.30, 0.33), "broken": (0.85, 0.50, 0.20)}.get(sect, (0.88, 0.80, 0.55)))
            glVertex2f(t_x(-T_HW * 1.6, zs), zs)
            glVertex2f(t_x(T_HW * 1.6, zs), zs)
            zs += 6.0
        glEnd()
        d = 4.5 / scale
        glBegin(GL_QUADS)
        glColor4f(1.0, 0.55, 0.1, 1.0)
        for c in m.draw_cars():
            if abs(c.x - p.x) < 200 and abs(c.z - p.z) < 200:
                glVertex2f(c.x - d, c.z - d); glVertex2f(c.x + d, c.z - d)
                glVertex2f(c.x + d, c.z + d); glVertex2f(c.x - d, c.z + d)
        for j in range(self.np_run):                                # the other players
            q = self.pool[j]
            if q is not p and abs(q.x - p.x) < 200 and abs(q.z - p.z) < 200:
                cc = MP_COLS[j]
                glColor4f(cc[0], cc[1], cc[2], 1.0)
                glVertex2f(q.x - d, q.z - d); glVertex2f(q.x + d, q.z - d)
                glVertex2f(q.x + d, q.z + d); glVertex2f(q.x - d, q.z + d)
        glEnd()
        glPopMatrix()
        if self.vp_cell:
            glScissor(*self.vp_cell)
        else:
            glDisable(GL_SCISSOR_TEST)
        th = p.h + math.pi
        ct, st = math.cos(th), math.sin(th)
        half = size / 2.0 - 7
        for (mx_, mz_, col) in m.marks():                           # gates / goal, clamped to the edge of the map
            dx, dz = mx_ - p.x, mz_ - p.z
            sx, sy = (dx * ct - dz * st) * scale, (dx * st + dz * ct) * scale
            k = max(abs(sx), abs(sy)) / half
            if k > 1.0:
                sx, sy = sx / k, sy / k
            rect2d(cx + sx - 4, cy + sy - 4, 8, 8, (col[0], col[1], col[2], 1.0))
        glColor4f(1.0, 0.95, 0.3, 1.0)
        glBegin(GL_TRIANGLES)
        glVertex2f(cx, cy - 10); glVertex2f(cx - 7, cy + 8); glVertex2f(cx + 7, cy + 8)
        glEnd()
        frame2d(x0, y0, size, size, (1, 1, 1, 0.8), 2)
        self.draw_compass(x0 + size + 52, y0 + 52, 40, p)

    def draw_minimap(self, w, h):
        if self.world.kind == "terrain":
            return self.draw_minimap_terrain(w, h)
        p, m, world = self.player, self.mode, self.world
        size, x0, y0 = 190, 18, 18
        scale = size / 300.0
        cx, cy = x0 + size / 2.0, y0 + size / 2.0
        rect2d(x0 - 4, y0 - 4, size + 8, size + 8, (0, 0, 0, 0.55))
        mx, my, ms, mvh = self.vp_map if self.vp_map else (0, 0, 1.0, h)
        glEnable(GL_SCISSOR_TEST)
        glScissor(int(mx + x0 * ms), int(my + (mvh - y0 - size) * ms), int(size * ms) + 1, int(size * ms) + 1)
        rect2d(x0, y0, size, size, (0.08, 0.10, 0.12, 1.0))
        glPushMatrix()
        glTranslatef(cx, cy, 0)
        glRotatef(math.degrees(p.h) + 180.0, 0, 0, 1)
        glScalef(scale, scale, 1)
        glTranslatef(-p.x, -p.z, 0)
        glCallList(world.mini)
        d = 4.5 / scale
        glColor4f(1.0, 0.55, 0.1, 1.0)
        glBegin(GL_QUADS)
        for c in m.draw_cars():
            if abs(c.x - p.x) < 200 and abs(c.z - p.z) < 200:
                glVertex2f(c.x - d, c.z - d); glVertex2f(c.x + d, c.z - d)
                glVertex2f(c.x + d, c.z + d); glVertex2f(c.x - d, c.z + d)
        glEnd()
        glPopMatrix()
        if self.vp_cell:
            glScissor(*self.vp_cell)                     # back to the cell, still clipped to it
        else:
            glDisable(GL_SCISSOR_TEST)
        # objective markers (clamped to the edge of the map)
        th = p.h + math.pi
        ct, st = math.cos(th), math.sin(th)
        half = size / 2.0 - 7
        for (mx, mz, col) in m.marks():
            dx, dz = mx - p.x, mz - p.z
            sx, sy = (dx * ct - dz * st) * scale, (dx * st + dz * ct) * scale
            k = max(abs(sx), abs(sy)) / half
            if k > 1.0:
                sx, sy = sx / k, sy / k
            rect2d(cx + sx - 4, cy + sy - 4, 8, 8, (col[0], col[1], col[2], 1.0))
        glColor4f(1.0, 0.95, 0.3, 1.0)
        glBegin(GL_TRIANGLES)
        glVertex2f(cx, cy - 10); glVertex2f(cx - 7, cy + 8); glVertex2f(cx + 7, cy + 8)
        glEnd()
        frame2d(x0, y0, size, size, (1, 1, 1, 0.8), 2)

    def draw_play_hud(self, w, h):
        p, m, t = self.player, self.mode, self.text
        car = p.model
        speed = math.hypot(p.vx, p.vz)
        # ---- speed lines ----
        inten = clamp((speed * 3.6 - 110.0) / 150.0, 0.0, 1.0) + (0.5 if p.boosting else 0.0)
        if inten > 0.02 and SETTINGS["lines"]:
            glBegin(GL_LINES)
            seed = int(self.t * 24)
            for k in range(36):
                a = k * math.pi * 2 / 36 + math.sin(k * 12.9898 + seed * 78.233) * 0.08
                r0 = min(w, h) * (0.48 + 0.12 * ((k * 7 + seed) % 5) / 5.0)
                r1 = r0 + min(w, h) * (0.12 + 0.2 * inten)
                glColor4f(1, 1, 1, 0.0); glVertex2f(w / 2 + math.cos(a) * r0 * 1.5, h / 2 + math.sin(a) * r0)
                glColor4f(1, 1, 1, 0.22 * min(1.0, inten)); glVertex2f(w / 2 + math.cos(a) * r1 * 1.5, h / 2 + math.sin(a) * r1)
            glEnd()
        # ---- minimap (city and road-trip worlds) ----
        if self.world.kind in ("city", "terrain") and SETTINGS["minimap"]:
            self.draw_minimap(w, h)
        if self.drift_on and self.np_run == 1:
            t.draw("DRIFT MODE", 20, h - 56, 34, (255, 170, 60))
        if self.np_run == 1 and self.player_lights() and VEHICLES[self.player.mi]["cat"] != "plane":
            t.draw("HEADLIGHTS", 20, h - 92, 26, (255, 245, 170))
        # ---- speedometer + rev arc ----
        gx, gy, gr = w - 190, h - 170, 120
        kmh = abs(p.vf) * 3.6
        frac = clamp(abs(p.vf) / (car["vmax"] * 1.15), 0.0, 1.0)
        a0, a1 = math.radians(225), math.radians(-45)
        arc2d(gx, gy, gr - 14, gr, a0, a1, (0, 0, 0, 0.55))
        k = clamp((frac - 0.4) / 0.5, 0, 1)
        if frac > 0.01:
            arc2d(gx, gy, gr - 14, gr, a0, a0 + (a1 - a0) * frac, (lerp(0.15, 1.0, k), lerp(0.80, 0.15, k), 1.0 - clamp(frac / 0.7, 0, 1) * 0.9, 1.0))
        arc2d(gx, gy, gr - 30, gr - 22, a0, a1, (0, 0, 0, 0.55))
        arc2d(gx, gy, gr - 30, gr - 22, a0 + (a1 - a0) * 0.88, a1, (1.0, 0.1, 0.1, 0.7))
        if p.rn > 0.01:
            arc2d(gx, gy, gr - 30, gr - 22, a0, a0 + (a1 - a0) * clamp(p.rn, 0, 1),
                  (1.0, 0.25, 0.2, 1.0) if p.rn > 0.88 else (0.9, 0.9, 0.95, 0.95))
        t.draw(str(int(kmh)), gx, gy - 50, 100, (255, 255, 255), "c")
        t.draw("KM/H", gx, gy + 28, 28, (200, 200, 200), "c")
        if car["gears"] <= 1:
            gear = "EV" if car["snd"]["kind"] == "electric" else "AUTO"
        elif p.vf < -0.5:
            gear = "R"
        elif kmh < 2 and not p.hold:
            gear = "N"
        else:
            gear = str(p.gear)
        if car["cat"] == "plane":
            t.draw("ALT %d m   THR %d%%" % (p.y, p.thr_set * 100), gx, gy + 62, 28, (255, 210, 60), "c")
            if p.stalling:
                t.draw("STALL!  NOSE DOWN + THROTTLE", w / 2, h * 0.22, 54, (255, 80, 70), "c")
        else:
            t.draw("GEAR " + gear, gx, gy + 62, 30, (255, 210, 60), "c")
        rect2d(gx - 100, gy + 105, 200, 14, (0, 0, 0, 0.55))
        rect2d(gx - 98, gy + 107, 196 * p.nitro, 10, (1.0, 0.6, 0.1, 1.0) if p.boosting else (0.2, 0.7, 1.0, 1.0))
        t.draw("BOOST (SHIFT)" if car["cat"] == "plane" else "NITRO (SHIFT)", gx, gy + 122, 20, (200, 220, 255), "c")
        # ---- top right ----
        t.draw(car["name"], w - 20, 16, 34, (255, 255, 255), "r")
        t.draw("%s   FPS %d   Cam: %s" % (car["label"], self.clock.get_fps(), self.cam.name), w - 20, 52, 20,
               (200, 200, 200), "r")
        # ---- mode HUD ----
        m.hud(w, h)
        # ---- popups ----
        shown = [pu for pu in m.popups if pu.get("pl") in (None, self.pi)]
        for i, pu in enumerate(reversed(shown)):
            k = pu["life"] / pu["max"]
            rise = (1 - k) * 40
            t.draw(pu["t"], w / 2, h * 0.33 + i * 52 - rise, pu["s"], pu["c"], "c", alpha=clamp(pu["life"] * 2.0, 0, 1))
        # ---- countdown ----
        if m.phase == "count" and m.key != "drag":
            n = int(math.ceil(m.count))
            frac = m.count - math.floor(m.count)
            t.draw(str(n), w / 2, h * 0.30, int(110 + 120 * frac), (255, 230, 90), "c", alpha=clamp(0.3 + frac, 0, 1))
        elif m.phase == "count":
            t.draw("STAGING ...", w / 2, h * 0.30, 70, (255, 230, 90), "c")
        # ---- screen flash ----
        if m.flash > 0.01:
            rect2d(0, 0, w, h, (m.flash_col[0], m.flash_col[1], m.flash_col[2], m.flash * 0.6))
        # ---- help / toast ----
        if self.show_help and self.state == "play" and m.phase in ("count", "run") and m.t < 25:
            lines = ["W/S gas - brake", "A/D steer", "SPACE handbrake", "SHIFT nitro", "H horn   C camera", "R reset   P pause"]
            if self.np_run > 1:
                lines = MP_HELP[self.pi]
            elif car["cat"] == "plane":
                lines = ["W/S throttle", "A/D bank + turn", "DOWN arrow: nose up", "UP arrow: nose down", "SPACE brakes  SHIFT boost", "H horn  C camera  R reset"]
            rect2d(14, h - 24 - 26 * len(lines), 270, 26 * len(lines) + 12, (0, 0, 0, 0.45))
            for i, ln in enumerate(lines):
                t.draw(ln, 24, h - 18 - 26 * len(lines) + i * 26, 22, (235, 235, 235), shadow=False)
        if self.toast[1] > 0:
            t.draw(self.toast[0], w / 2, h - 60, 34, (255, 255, 255), "c", alpha=clamp(self.toast[1], 0, 1))
        if self.paused:
            rect2d(0, 0, w, h, (0, 0, 0, 0.62))
            t.draw("PAUSED", w / 2, h / 2 - 150, 100, (255, 255, 255), "c")
            opts = ["ENTER / P : resume", "R : restart", "Q : quit to menu"]
            if m.key == "open":
                opts.insert(2, "G : garage")
            for i, o in enumerate(opts):
                t.draw(o, w / 2, h / 2 - 20 + i * 46, 36, (255, 215, 90), "c")

    def draw_result(self, w, h):
        r, t = self.result, self.text
        k = clamp(self.result_t * 2.5, 0, 1)
        rect2d(0, 0, w, h, (0, 0, 0, 0.55 * k))
        for c in self.confetti:
            glColor4f(c[4][0], c[4][1], c[4][2], 0.95)
            cx, cy = c[0] * w, c[1] * h
            s = 6 + 3 * math.sin(c[5])
            glBegin(GL_QUADS)
            glVertex2f(cx - s, cy - s * 0.5); glVertex2f(cx + s, cy - s * 0.5)
            glVertex2f(cx + s, cy + s * 0.5); glVertex2f(cx - s, cy + s * 0.5)
            glEnd()
        slide = 1 - (1 - k) ** 3
        col = (120, 255, 140) if r["win"] else (255, 110, 100)
        t.draw(r["title"], w / 2, 70 - 100 * (1 - slide), 110, col, "c", alpha=k)
        if r["level"]:
            t.draw("Level %d  -  %s" % (r["level"]["n"], r["level"]["name"]), w / 2, 180, 34, (230, 230, 230), "c", alpha=k)
        y = 235
        for ln in r["lines"] + r.get("notes", []):
            t.draw(ln, w / 2, y, 36, (255, 215, 90) if "NEW BEST" in ln else (255, 255, 255), "c", alpha=k)
            y += 46
        if (r["level"] and r["win"]) or r["extra"].get("road_stars"):
            for i in range(3):
                appear = 0.8 + i * 0.5
                if self.result_t > appear:
                    if i < r["stars"]:
                        if self.stars_played <= i:
                            self.audio.play("star")
                            self.stars_played = i + 1
                        sc = 1.0 + 0.8 * max(0.0, 1.0 - (self.result_t - appear) * 4.0)
                        star2d(w / 2 + (i - 1) * 120, y + 70, 48 * sc, (1.0, 0.85, 0.2, 1.0))
                    else:
                        star2d(w / 2 + (i - 1) * 120, y + 70, 48, (1, 1, 1, 0.15))
        names = self.result_buttons()
        for i, rc in enumerate(self.result_rects(w, h)):
            self.draw_button(rc, names[i], i == self.res_sel, k, 30)
        t.draw("R: retry     ESC: menu", w / 2, h - 60, 22, (170, 170, 170), "c")


def main():
    Game().run()


if __name__ == "__main__":
    main()
