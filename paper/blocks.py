"""Regenerate the example in Figure 1 using Python 3 and ReportLab 4."""
from pathlib import Path
from math import log10
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

def example(d, n):
    ell, j = divmod(n, d)
    q = 1000 * 10**ell
    m = (5*q + 17)//18 + 5*j
    u = q + 18*j
    assert (18*m)//5 == u
    return u

def draw():
    c = Canvas(str(Path(__file__).with_name("blocks.pdf")), pagesize=(454, 143),
               invariant=True, pageCompression=1)
    c.setTitle("Two block lengths at the rational slope 18/5")
    c.setAuthor("ritsu-works")
    ink, grid = "#243747", "#D7E0E2"
    def label(x,y,s,color=ink,align="left",size=9,bold=False):
        c.setFillColor(HexColor(color))
        c.setFont("Helvetica-Bold" if bold else "Helvetica",size)
        method={"right":c.drawRightString,"left":c.drawString,"mid":c.drawCentredString}[align]
        method(x,y,s)
    x = lambda n: 28 + 14*n
    y = lambda z: 22 + 17*(log10(z)-3)
    for k in range(3, 10):
        h = y(10**k)
        c.setLineWidth(.45)
        c.setStrokeColor(HexColor(grid))
        c.line(26,h,x(24)+4,h)
        label(14,h-3,"10",align="right",size=8)
        label(15,h+1,str(k),size=6)
    label(2,135,"Value",size=8,bold=True)
    for i in range(0,25,4):
        label(x(i),7,str(i),align="mid",size=8)
    label(375,7,"Index n",size=8,bold=True)
    for d,color in [(4,"#B44722"), (12,"#086C70")]:
        values=[example(d,n) for n in range(101)]
        assert all(a<b for a,b in zip(values,values[1:]))
        assert all(values[i+2*d] == 11*values[i+d]-10*values[i] for i in range(101-2*d))
        c.setFillColor(HexColor(color))
        c.setStrokeColor(HexColor(color))
        c.setLineWidth(1.05)
        for i in range(24):
            c.line(x(i),y(values[i]),x(i+1),y(values[i+1]))
        for i in range(25):
            if d==4:
                c.circle(x(i),y(values[i]),1.9,stroke=0,fill=1)
            else:
                c.rect(x(i)-1.55,y(values[i])-1.55,3.1,3.1,stroke=0,fill=1)
        h=y(values[24])
        label(375,h-3,f"d = {d}",color,bold=True,size=10)
        label(375,h-15,"rate %.3f" % (10**(1/d)),size=8)
    c.showPage()
    c.save()

if __name__ == "__main__":
    draw()
