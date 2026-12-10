# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Nandi’s conjecture on LOCC monotonicity of the mutually unbiased bases correlation I₂ under binary local instruments

## Original statement

    For a bipartite state of local dimension $d\ge 2$, choose an ordered pair of orthonormal bases $(a,a')$ for Alice and $(b,b')$ for Bob. Write $s=(a,a',b,b')$ for the setting. For a positive semidefinite operator $X$ on $\mathbb C^d\otimes\mathbb C^d$, define the two-basis mutual predictability and its supremum by
    
    $$
    I_2^s(X)=\sum_{i=0}^{d-1}\langle a_i\otimes b_i, X(a_i\otimes b_i)\rangle
    +\sum_{i=0}^{d-1}\langle a'_i\otimes b'_i, X(a'_i\otimes b'_i)\rangle,
    \qquad I_2^{\max}(X)=\sup_s I_2^s(X).
    $$
    
    In the binary-instrument case of Nandi’s LOCC conjecture, consider instruments acting on Alice's system with unnormalized output branches $\tau_1,\tau_2$. Does at least one of the following universal assertions hold?
    
    1. **Fixed setting.** For every $d\ge 2$, every setting $s$, every density matrix $\rho$, and every such instrument, the same setting on the input and both branches satisfies
    
    $$
    I_2^s(\tau_1)+I_2^s(\tau_2)\le I_2^s(\rho).
    $$
    
    2. **Supremum over settings.** For every $d\ge 2$, every density matrix $\rho$, and every such instrument, taking the supremum separately for the input and each branch gives
    
    $$
    I_2^{\max}(\tau_1)+I_2^{\max}(\tau_2)\le I_2^{\max}(\rho).
    $$

## Source or original work

    Sumit Nandi, “Genuine multipartite entanglement detection with mutually unbiased bases (MUBs),” arXiv:2509.24045v1, 28 September 2025. §II, p. 2, the unnumbered Conjecture “The quantity I₂ is monotonically non-increasing under LOCC operations,” with the definition in Eqs. (2)–(5) and the binary-instrument inequality in Eq. (10).

## Definitions and assumptions

    The two bases on each side are mutually unbiased. For all $0\le i,j<d$,
    
    $$
    |\langle a_i,a'_j\rangle|^2=|\langle b_i,b'_j\rangle|^2=1/d.
    $$
    
    The state $\rho$ is positive semidefinite with $\operatorname{Tr}(\rho)=1$. The instrument has one Kraus operator per outcome, with $E_1,E_2\in M_d(\mathbb C)$ and $E_1^\dagger E_1+E_2^\dagger E_2=I_d$. Bob's system is acted on by the identity. For $k=1,2$ set
    
    $$
    \tau_k=(E_k\otimes I_d)\rho(E_k\otimes I_d)^\dagger,\qquad
    p_k=\operatorname{Tr}(\tau_k).
    $$
    
    For $p_k>0$, the conditional state is $\rho_k=\tau_k/p_k$. Each expression in the branch sum equals $p_k$ times the corresponding expression on $\rho_k$. This uses linearity for the fixed setting and positive homogeneity for the supremum. A branch with $p_k=0$ contributes zero.
