TARGET := main
TEX := $(TARGET).tex
BIB := references.bib
FIGS := $(wildcard figures/*.tex)

.PHONY: all clean distclean

all: $(TARGET).pdf

$(TARGET).pdf: $(TEX) $(BIB) $(FIGS)
	pdflatex -interaction=nonstopmode -halt-on-error $(TARGET)
	bibtex $(TARGET)
	pdflatex -interaction=nonstopmode -halt-on-error $(TARGET)
	pdflatex -interaction=nonstopmode -halt-on-error $(TARGET)

clean:
	rm -f $(TARGET).aux $(TARGET).bbl $(TARGET).blg $(TARGET).log \
	      $(TARGET).out $(TARGET).toc $(TARGET).fls $(TARGET).fdb_latexmk \
	      $(TARGET).synctex.gz

distclean: clean
	rm -f $(TARGET).pdf
