import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange981J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 836))
def erdos1011PriceS10A6L7EdgeRange981J0Table : List Erdos1011PriceWitness := [
  ⟨981, 1, 6, 4, 48⟩,
  ⟨981, 4, 6, 2, 46⟩,
  ⟨981, 5, 6, 4, 78⟩,
  ⟨981, 16, 6, 2, 46⟩,
  ⟨981, 17, 6, 4, 76⟩,
  ⟨981, 20, 6, 4, 74⟩,
  ⟨981, 21, 6, 4, 96⟩,
  ⟨981, 64, 6, 4, 48⟩,
  ⟨981, 68, 6, 4, 76⟩,
  ⟨981, 80, 6, 4, 78⟩,
  ⟨981, 84, 6, 4, 96⟩,
  ⟨981, 128, 6, 6, 48⟩,
  ⟨981, 129, 5, 6, 79⟩,
  ⟨981, 132, 5, 6, 78⟩,
  ⟨981, 133, 4, 6, 96⟩,
  ⟨981, 144, 5, 6, 78⟩,
  ⟨981, 145, 4, 6, 94⟩,
  ⟨981, 148, 4, 6, 94⟩,
  ⟨981, 149, 4, 6, 104⟩,
  ⟨981, 192, 5, 6, 79⟩,
  ⟨981, 196, 4, 6, 94⟩,
  ⟨981, 208, 4, 6, 96⟩,
  ⟨981, 212, 4, 6, 104⟩,
  ⟨981, 256, 6, 6, 48⟩,
  ⟨981, 257, 5, 6, 79⟩,
  ⟨981, 260, 5, 6, 78⟩,
  ⟨981, 261, 4, 6, 96⟩,
  ⟨981, 272, 5, 6, 78⟩,
  ⟨981, 273, 4, 6, 94⟩,
  ⟨981, 276, 4, 6, 94⟩,
  ⟨981, 277, 4, 6, 104⟩,
  ⟨981, 320, 5, 6, 79⟩,
  ⟨981, 324, 4, 6, 94⟩,
  ⟨981, 336, 4, 6, 96⟩,
  ⟨981, 340, 4, 6, 104⟩,
  ⟨981, 384, 4, 8, 72⟩,
  ⟨981, 385, 4, 8, 88⟩,
  ⟨981, 388, 4, 8, 88⟩,
  ⟨981, 389, 4, 8, 98⟩,
  ⟨981, 400, 4, 8, 88⟩,
  ⟨981, 401, 4, 8, 96⟩,
  ⟨981, 404, 4, 8, 96⟩,
  ⟨981, 405, 4, 8, 100⟩,
  ⟨981, 448, 4, 8, 88⟩,
  ⟨981, 452, 4, 8, 96⟩,
  ⟨981, 464, 4, 8, 98⟩,
  ⟨981, 468, 4, 8, 100⟩,
  ⟨981, 512, 6, 6, 48⟩,
  ⟨981, 513, 5, 6, 79⟩,
  ⟨981, 516, 5, 6, 78⟩,
  ⟨981, 517, 4, 6, 96⟩,
  ⟨981, 528, 5, 6, 78⟩,
  ⟨981, 529, 4, 6, 94⟩,
  ⟨981, 532, 4, 6, 94⟩,
  ⟨981, 533, 4, 6, 104⟩,
  ⟨981, 576, 5, 6, 79⟩,
  ⟨981, 580, 4, 6, 94⟩,
  ⟨981, 592, 4, 6, 96⟩,
  ⟨981, 596, 4, 6, 104⟩,
  ⟨981, 640, 4, 8, 72⟩,
  ⟨981, 641, 4, 8, 88⟩,
  ⟨981, 644, 4, 8, 88⟩,
  ⟨981, 645, 4, 8, 98⟩,
  ⟨981, 656, 4, 8, 88⟩,
  ⟨981, 657, 4, 8, 96⟩,
  ⟨981, 660, 4, 8, 96⟩,
  ⟨981, 661, 4, 8, 100⟩,
  ⟨981, 704, 4, 8, 88⟩,
  ⟨981, 708, 4, 8, 96⟩,
  ⟨981, 720, 4, 8, 98⟩,
  ⟨981, 724, 4, 8, 100⟩,
  ⟨981, 768, 4, 8, 72⟩,
  ⟨981, 769, 4, 8, 88⟩,
  ⟨981, 772, 4, 8, 88⟩,
  ⟨981, 773, 4, 8, 98⟩,
  ⟨981, 784, 4, 8, 88⟩,
  ⟨981, 785, 4, 8, 96⟩,
  ⟨981, 788, 4, 8, 96⟩,
  ⟨981, 789, 4, 8, 100⟩,
  ⟨981, 832, 4, 8, 88⟩]

theorem erdos1011PriceS10A6L7EdgeRange981J0Keys : erdos1011PriceS10A6L7EdgeRange981J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange981J0Domain 981 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange981J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange981J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange981J0 {R J : Nat}
    (hR : 981 ≤ R ∧ R < 982) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 836)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange981J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange981J0Keys erdos1011PriceS10A6L7EdgeRange981J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange981J0
