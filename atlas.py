"""Extract the paper's TikZ drawings and captions in their original order."""
from pathlib import Path
import re

root = Path(__file__).resolve().parent
src = (root / 'permutation-strips.tex').read_text(encoding='utf-8')
pre = src.split(r'\begin{document}')[0]
pre = re.sub(r'\\usepackage\[paperwidth=.*?\]\{geometry\}', lambda m: r'''\usepackage[paperwidth=515pt,paperheight=433pt,textwidth=6in,hcentering,
    top=24pt,bottom=29pt,headheight=0pt,headsep=0pt,footskip=14pt]{geometry}''', pre, flags=re.S)
pre = pre.replace(r'pdftitle={Permutation strips and sharp Favard decay}',
                  r'pdftitle={Permutation strips and sharp Favard decay. Figures and captions}')
pre = pre.replace(r'\pdfbookmark[2]{Figure', r'\pdfbookmark[1]{Figure')
pre = pre.replace(r'\par\medskip' + '\n  \\parbox', r'\par\vspace{15pt}' + '\n  \\parbox')
drawings = re.findall(r'\\begin\{drawing\}.*?\\end\{drawing\}', src, flags=re.S)
if not drawings:
    raise ValueError('No drawings found in the paper.')
pages = [r'\vspace*{\fill}' + '\n' + drawing + '\n' + r'\vfill\null' for drawing in drawings]
body = r'''\begin{document}
\pagestyle{plain}\thispagestyle{plain}
''' + '\n\\clearpage\n'.join(pages) + '\n\\end{document}\n'
(root / 'permutation-strips-figures.tex').write_text(pre + body, encoding='utf-8')
