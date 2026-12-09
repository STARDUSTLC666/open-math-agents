"""Draw the certified disks and numerical level curves. Requires reportlab."""
from cmath import exp
from math import pi
from pathlib import Path

from reportlab.graphics import renderSVG
from reportlab.graphics.shapes import Circle, Drawing, Line, Polygon, Rect, String
from reportlab.lib.colors import HexColor

ROOTS = [1.5 + 0j, -.75 + 1.25j, -.75 - 1.25j]
ink, mute, grid = map(HexColor, ['#142d39', '#486475', '#d9e3e8'])
teal, fill, violet = map(HexColor, ['#006e68', '#9ddfd0', '#7056a1'])
paper = HexColor('#ffffff')
d = Drawing(940, 464)
d.add(Rect(0, 0, 940, 464, fillColor=paper, strokeColor=None))


def label(x, y, s, size=11, color=ink, bold=False, anchor='start'):
    d.add(String(x, y, s, fontName='Helvetica-Bold' if bold else 'Helvetica',
                 fontSize=size, fillColor=color, textAnchor=anchor))


def line(x, y, xx, yy, color=grid, width=.7, dash=None):
    d.add(Line(x, y, xx, yy, strokeColor=color, strokeWidth=width, strokeDashArray=dash))


def boundary(a):
    pts = []
    for j in range(240):
        direction = exp(2j*pi*j/240)
        lo, hi = 0., .2
        for _ in range(48):
            t = (lo + hi)/2
            z = a + t*direction
            if abs(z**3 - z/8 - 51/16) < 1:
                lo = t
            else:
                hi = t
        z = a + (lo+hi)/2*direction
        assert abs(abs(z**3 - z/8 - 51/16)-1) < 1e-12
        pts.append(z)
    return pts


def plot(cx, cy, scale, origin, radius, roots, tick, overview):
    def xy(z):
        w = z-origin
        return (cx+scale*w.real, cy+scale*w.imag)
    w = radius*scale
    d.add(Rect(cx-w, cy-w, 2*w, 2*w, fillColor=paper, strokeColor=grid, strokeWidth=.65))
    line(cx-w, cy, cx+w, cy); line(cx, cy-w, cx, cy+w)
    for k in [-1, 1]:
        x, y = cx+k*tick*scale, cy+k*tick*scale
        line(x,cy-2,x,cy+2,mute); line(cx-2,y,cx+2,y,mute)
        label(x, cy-w-13, f'{origin.real+k*tick:g}', 9, mute, anchor='middle')
        label(cx-w-5,y-3,f'{origin.imag+k*tick:g}',9,mute,anchor='end')
    label(cx,cy-w-13,f'{origin.real:g}',9,mute,anchor='middle')
    if overview:
        d.add(Circle(cx, cy, 1.5*scale, fillColor=None, strokeColor=mute,
                     strokeWidth=1.05, strokeDashArray=[6,4]))
    for a in roots:
        x,y=xy(a)
        pts=[v for z in boundary(a) for v in xy(z)]
        d.add(Polygon(pts, fillColor=fill, strokeColor=teal, strokeWidth=1.25))
        d.add(Circle(x,y,scale/5,fillColor=None,strokeColor=violet,
                     strokeWidth=1.5,strokeDashArray=[4,3]))
        d.add(Circle(x,y,2.8,fillColor=ink,strokeColor=paper,strokeWidth=.65))
        dx,dy=(7,7) if not overview else (1,scale/5+6)
        label(x+dx,y+dy,'abc'[ROOTS.index(a)],11,ink,True)


label(37,427,'An explicit cubic counterexample',26,ink,True)
label(38,402,'P(z) = z^3 - z/8 - 51/16',14,mute)
label(104,366,'All three roots',15,ink,True)
label(551,366,'Detail at a = 3/2',15,ink,True)
plot(239,210,73.,0j,1.86,ROOTS,1,True)
plot(694,210,545.,ROOTS[0],.25,[ROOTS[0]],.2,False)
line(38,44,58,44,teal,2.5); label(65,40,'|P(z)| = 1 (numerical contour)',10,mute)
line(313,44,333,44,violet,1.6,[4,3]); label(340,40,'certified radius 1/5 about each root',10,mute)
line(651,44,671,44,mute,1.1,[6,4]); label(678,40,'root bound |z| = 3/2',10,mute)
label(38,18,'The shaded interiors illustrate |P(z)| < 1. The disk containment and diameter bounds are proved in Lean.',10,mute)
renderSVG.drawToFile(d, str(Path(__file__).with_name('geometry.svg')))
