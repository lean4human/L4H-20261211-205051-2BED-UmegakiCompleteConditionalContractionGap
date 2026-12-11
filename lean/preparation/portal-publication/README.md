# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can Umegaki relative entropy separate complete and conditional contraction?

## Original statement

    Does there exist a finite-dimensional quantum channel $\mathcal N\colon A\to B$ for which the complete contraction coefficient for Umegaki relative entropy is strictly smaller than its conditional contraction coefficient, $\eta_{D_{\mathrm U}}^c(\mathcal N)<\eta_{D_{\mathrm U}}^\Delta(\mathcal N)$?
    
    For a finite-dimensional quantum reference $R$, let $\rho'$ and $\sigma'$ be the outputs of $\operatorname{id}_R\otimes\mathcal N$ on $\rho_{RA}$ and $\sigma_{RA}$. Let $\rho_R$ and $\sigma_R$ be the reference marginals, and write $m=D_{\mathrm U}(\rho_R\Vert\sigma_R)$. The coefficients are
    
    $$
    \eta_{D_{\mathrm U}}^c(\mathcal N)=
    \sup_{\substack{R,\rho_{RA},\sigma_{RA}\\\rho_R=\sigma_R}}
    \frac{D_{\mathrm U}(\rho'\Vert\sigma')}{D_{\mathrm U}(\rho_{RA}\Vert\sigma_{RA})},
    \qquad
    \eta_{D_{\mathrm U}}^\Delta(\mathcal N)=
    \sup_{R,\rho_{RA},\sigma_{RA}}
    \frac{D_{\mathrm U}(\rho'\Vert\sigma')-m}
         {D_{\mathrm U}(\rho_{RA}\Vert\sigma_{RA})-m}.
    $$

## Source or original work

    Christoph Hirche, Ian George, Theshani Nuradha, and Mark M. Wilde, Conditional contraction coefficients and their applications to quantum networks, first arXiv version posted August 27, 2026. Section Nine, second bullet, printed page seventy-two, the sentence singling out relative entropy.

## Definitions and assumptions

    The channel is completely positive and trace preserving. Its input and output dimensions are arbitrary positive finite integers. Each supremum ranges over all finite-dimensional quantum reference systems and all admissible pairs of joint density operators, including singular states. The reference dimension has no fixed upper bound. Umegaki relative entropy is $D_{\mathrm U}(\rho\Vert\sigma)=\operatorname{Tr}\bigl[\rho(\log\rho-\log\sigma)\bigr]$ on $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$, using the logarithms on the corresponding supports, and is $+\infty$ otherwise. Keep pairs with finite joint input divergence and a strictly positive denominator in each ratio. For these pairs, relative entropy is finite on the outputs and the reference marginals by data processing. The channel preserves the reference marginals. Assign value zero to an empty optimization.
