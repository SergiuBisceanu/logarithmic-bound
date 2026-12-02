"""Render half-swap.gif with Pillow. All positions are in the endpoint or strip coordinates."""
from pathlib import Path
from PIL import Image, ImageDraw, ImageFont

HERE = Path(__file__).resolve().parent
W, H = 840, 458
BG, INK, SOFT, GRID = "#fffdf9", "#252a30", "#565d62", "#deddd7"
RED, BLUE, BOTH = "#aa3b42", "#21638b", "#714878"
PALE_RED, PALE_BLUE = "#f3d9d7", "#d9e8ef"
ORDER = [5, 1, 7, 3, 4, 0, 6, 2, 8, 9]  # 10 columns, indexed from zero
INNER = [0, 2, 1]
R0, T = 0.1, 0.2
FPS = 8

def font(size, serif=False):
    candidates = (["Georgia.ttf", "DejaVuSerif.ttf"] if serif else ["Arial.ttf", "DejaVuSans.ttf"])
    for name in candidates:
        for directory in [Path("/System/Library/Fonts/Supplemental"), Path("/usr/share/fonts/truetype/dejavu"), Path(".")]:
            try:
                return ImageFont.truetype(str(directory / name), size)
            except OSError:
                continue
    return ImageFont.load_default(size=size)

TITLE, LABEL, SMALL, CAPTION = font(27, True), font(16), font(13), font(17, True)

def mix(a, b, t): return (1-t)*a+t*b
def ease(t):
    t = min(1., max(0., t))
    return t*t*(3-2*t)

class Plot:
    def __init__(self, d, x, y, w=230, h=224):
        self.d, self.box = d, (x, y, w, h)
    def xy(self, a, b):
        x,y,w,h = self.box
        return (round(x+w*a), round(y+h*(1-b)))
    def rect(self,a,b,c,e,fill,outline=None,width=1):
        self.d.rectangle([self.xy(a,e),self.xy(c,b)],fill,outline,width=width)
    def line(self,pts,col,width=1):
        self.d.line([self.xy(*v) for v in pts], fill=col, width=width)
    def strip(self,a,b,w,col,edge):
        p=[self.xy(a,0),self.xy(a+w,0),self.xy(b+w,1),self.xy(b,1)]
        self.d.polygon(p,fill=col); self.d.line(p+[p[0]],edge,2)
    def dot(self,a,b,col):
        x,y=self.xy(a,b); self.d.ellipse((x-4,y-4,x+4,y+4),col)

def text(d,x,y,s,f=LABEL,col=INK):
    d.text((x,y),s,font=f,fill=col)
def dashed(d, first, last):
    x,y=first
    for px in range(x,last[0],9): d.line((px,y,min(px+4,last[0]),y),SOFT)
def outline(p):
    p.line([(0,0),(1,0),(1,1),(0,1),(0,0)],INK,1)
def section(t, children=3):
    parts=sorted((mix(i/3,j/3,t),mix((i+1)/3,(j+1)/3,t)) for i,j in enumerate(INNER[:children]))
    out=[]
    for a,b in parts:
        if out and a <= out[-1][1]: out[-1]=(out[-1][0],max(out[-1][1],b))
        else: out.append((a,b))
    return out

def endpoint_grid(plot):
    for tick in range(11):
        value = tick / 10
        plot.line([(value, 0), (value, 1)], GRID)
        plot.line([(0, value), (1, value)], GRID)
    colours = [(PALE_RED, RED), (PALE_BLUE, BLUE)]
    for column, row in enumerate(ORDER):
        fill, edge = colours[column] if column < 2 else ("#d7d7d2", "#b9bab5")
        plot.rect(column / 10, row / 10, (column + 1) / 10, (row + 1) / 10,
                  fill, edge, 2 if column < 2 else 1)
    plot.dot(.05, .55, RED)
    plot.dot(.15, .15, BLUE)
    outline(plot)


def dictionary(d, t, zoom=False, enlargement=1., children=3):
    left = Plot(d, 72, 108)
    right = Plot(d, 502, 108)
    left_title = "Inside the red endpoint square" if zoom else "Endpoint pairs (a, b)"
    right_title = "Subdivide both strips alike" if zoom else "The strips in the square (x, t)"
    text(d, 68, 71, left_title)
    text(d, 498, 71, right_title)
    endpoint_grid(left)
    if zoom:
        # Enlarge a solid parent before placing any of its three children.
        side = mix(.1, 1., enlargement)
        origin = mix(.5, 0., enlargement)
        left.rect(0, origin, side, origin + side, PALE_RED if children == 0 else BG, RED, 2)
        if children:
            for i, j in enumerate(INNER[:children]):
                left.rect(i/3, j/3, (i+1)/3, (j+1)/3, PALE_RED, RED, 2)
            for k in (1/3, 2/3):
                left.line([(k, 0), (k, 1)], GRID)
                left.line([(0, k), (1, k)], GRID)
            left.line([(0,0), (1,0), (1,1), (0,1), (0,0)], RED, 2)
        text(d, 64, 343, "local bottom endpoint", SMALL)
        text(d, 15, 113, "local top", SMALL)
        text(d, 15, 132, "endpoint", SMALL)
    else:
        text(d, 65, 344, "0", SMALL)
        text(d, 294, 344, "1", SMALL)
        text(d, 117, 344, "bottom endpoint a", SMALL)
        text(d, 10, 117, "top", SMALL)
        text(d, 10, 134, "endpoint b", SMALL)
    for a,b,col,edge in [(0,.5,PALE_RED,RED),(.1,.1,PALE_BLUE,BLUE)]:
        if zoom and children:
            for i,j in enumerate(INNER[:children]):
                right.strip(a+i*R0/3,b+j*R0/3,R0/3,col,edge)
        else:
            right.strip(a,b,R0,col,edge)
            right.line([(a+.05,0),(b+.05,1)],edge,2)
    outline(right)
    dashed(d,right.xy(0,t),right.xy(1,t))
    if zoom and children:
        for l,h in section(t, children):
            right.line([(.1+R0*l,t),(.1+R0*h,t)],BOTH,5)
    else:
        for a,b,col in [(0,.5,RED),(.1,.1,BLUE)]: right.dot(mix(a+.05,b+.05,t),t,col)
        if abs(t-T)<1.e-7: right.line([(.1,t),(.2,t)],BOTH,5)
    x,y=right.xy(1,t); text(d,x+7,y-8,"t = %.2f"%t,SMALL)
    text(d,500,343,"0",SMALL); text(d,726,343,"1",SMALL); text(d,548,343,"strip position x",SMALL)
    text(d,437,105,"top",SMALL); text(d,437,313,"bottom",SMALL)
    text(d,349,204,"maps to",SMALL,SOFT)
    d.line((347,231,405,231),SOFT,2); d.polygon([(405,231),(398,227),(398,235)],SOFT)

def sweep(d,s):
    text(d,48,72,"Keep height t = 0.20 fixed. Narrow the pieces from 1/10 to 1/20.",LABEL)
    x0,w=204,267
    pos=lambda x:round(x0+w*x)
    F=section(T)
    rows=[("fixed blue",BLUE,0),("moving red",RED,s),("covered twice",BOTH,None)]
    for j,(label,col,off) in enumerate(rows):
        y=155+64*j
        text(d,45,y-12,label,LABEL,col);d.line((pos(0),y,pos(2),y),GRID)
        segs=[(a+off,b+off) for a,b in F] if off is not None else [
            (max(a,c+s),min(b,e+s)) for a,b in F for c,e in F if max(a,c+s)<min(b,e+s)]
        for a,b in segs: d.rounded_rectangle((pos(a),y-6,pos(b),y+6),radius=2,fill=col)
    # Follow the same two section points as the width changes.
    for q,y,col,lab in [(.70,155,BLUE,"y"),(.20+s,219,RED,"x + s")]:
        px=pos(q)
        d.ellipse((px-5,y-5,px+5,y+5), fill=BG, outline=col, width=2)
        text(d,px-3,y-25,lab,SMALL,col)
    if abs(s-.5)<1.e-8:
        px=pos(.70)
        for py in range(165,192,8): d.line((px,py,px,py+4),BOTH,2)
    for k in (0,1,2):
        x=pos(k);d.line((x,311,x,318),INK);text(d,x-4,324,str(k),SMALL)
    text(d,44,345,"Relative shift s = %.2f widths"%s,LABEL)
    text(d,465,345,"Distances in units of the current piece width",SMALL,SOFT)

def draw(frame):
    sec=frame/FPS
    im=Image.new("RGB",(W,H),BG); d=ImageDraw.Draw(im)
    if sec<6:
        text(d,32,17,"One endpoint square records one strip.",TITLE)
        t=T*ease((sec-.7)/3.5); dictionary(d,t)
        caption="A dot (a, b) draws the segment from a on the bottom to b on the top."
        if sec>4.1: caption="At t = 0.20 the red strip covers the same interval as its fixed blue neighbour."
    elif sec<12:
        text(d,32,17,"Refining a square means subdividing both ends.",TITLE)
        elapsed = sec - 6
        enlargement = ease(elapsed / 1.45)
        children = sum(elapsed >= threshold for threshold in (2., 2.8, 3.6))
        dictionary(d, T, zoom=True, enlargement=enlargement, children=children)
        if children == 0:
            caption = "Enlarge the red square. So far it is solid."
        elif children < 3:
            caption = "Subdivide its two ends and place each matched third in turn."
        else:
            caption = "Match thirds in the order 1, 3, 2. At this height the red and blue gaps agree."
    else:
        text(d,32,17,"At one height, slide a copy past itself.",TITLE)
        if sec < 15.5:
            s=.5*ease((sec-12.4)/3.1)
        elif sec < 17.6:
            s=.5
        else:
            s=.5+.5*ease((sec-17.6)/2.6)
        sweep(d,s)
        caption="Every pair x < y meets once as the red copy slides, at s = y − x."
        if abs(s-.5)<1.e-8:
            caption="The red point x = 0.20 meets the blue point y = 0.70 at shift 0.50."
    d.line((32,386,808,386),GRID)
    text(d,32,403,caption,CAPTION)
    return im

if __name__=="__main__":
    # Use one palette for all frames so thin mathematical lines keep their colour.
    key=[draw(i*FPS) for i in (0,5,8,14,16,19)]
    sheet=Image.new("RGB",(W,6*H))
    for j,im in enumerate(key): sheet.paste(im,(0,j*H))
    pal=sheet.quantize(colors=192)
    frames=[draw(i).quantize(palette=pal,dither=Image.Dither.NONE) for i in range(21*FPS)]
    frames[0].save(HERE/"half-swap.gif",save_all=True,append_images=frames[1:],
                   duration=1000//FPS,loop=0,disposal=1,optimize=True)
