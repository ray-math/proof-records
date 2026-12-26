import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange366Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange366Table : List Erdos1011PriceWitness := [
  ⟨366, 2, 8, 6, 52⟩,
  ⟨366, 4, 8, 8, 52⟩,
  ⟨366, 8, 8, 6, 52⟩,
  ⟨366, 10, 8, 8, 84⟩,
  ⟨366, 32, 8, 6, 52⟩,
  ⟨366, 34, 8, 8, 84⟩,
  ⟨366, 36, 6, 8, 86⟩,
  ⟨366, 40, 8, 8, 86⟩,
  ⟨366, 42, 8, 8, 104⟩,
  ⟨366, 64, 8, 6, 52⟩,
  ⟨366, 66, 8, 8, 86⟩,
  ⟨366, 68, 6, 8, 86⟩,
  ⟨366, 72, 8, 8, 84⟩,
  ⟨366, 74, 8, 8, 104⟩,
  ⟨366, 256, 8, 8, 52⟩,
  ⟨366, 258, 6, 8, 86⟩,
  ⟨366, 260, 6, 10, 78⟩,
  ⟨366, 264, 6, 8, 86⟩,
  ⟨366, 266, 6, 10, 100⟩,
  ⟨366, 288, 6, 8, 86⟩,
  ⟨366, 290, 6, 10, 100⟩,
  ⟨366, 292, 6, 10, 94⟩,
  ⟨366, 296, 6, 10, 102⟩,
  ⟨366, 298, 6, 10, 106⟩,
  ⟨366, 320, 6, 8, 86⟩,
  ⟨366, 322, 6, 10, 102⟩,
  ⟨366, 324, 6, 10, 94⟩,
  ⟨366, 328, 6, 10, 100⟩,
  ⟨366, 330, 6, 10, 106⟩,
  ⟨367, 1, 6, 6, 52⟩,
  ⟨367, 2, 6, 6, 52⟩,
  ⟨367, 4, 6, 6, 52⟩,
  ⟨367, 5, 6, 8, 84⟩,
  ⟨367, 8, 6, 4, 52⟩,
  ⟨367, 9, 6, 6, 84⟩,
  ⟨367, 10, 6, 6, 84⟩,
  ⟨367, 32, 6, 4, 52⟩,
  ⟨367, 33, 6, 6, 84⟩,
  ⟨367, 34, 6, 6, 84⟩,
  ⟨367, 36, 6, 6, 84⟩,
  ⟨367, 37, 6, 8, 106⟩,
  ⟨367, 40, 6, 6, 84⟩,
  ⟨367, 41, 6, 8, 106⟩,
  ⟨367, 42, 6, 8, 106⟩,
  ⟨367, 64, 6, 6, 52⟩,
  ⟨367, 66, 6, 8, 84⟩,
  ⟨367, 68, 6, 8, 84⟩,
  ⟨367, 72, 6, 6, 84⟩,
  ⟨367, 74, 6, 8, 106⟩,
  ⟨367, 256, 6, 6, 52⟩,
  ⟨367, 257, 6, 8, 84⟩,
  ⟨367, 258, 6, 8, 84⟩,
  ⟨367, 260, 6, 8, 84⟩,
  ⟨367, 261, 4, 10, 106⟩,
  ⟨367, 264, 6, 6, 84⟩,
  ⟨367, 265, 6, 8, 106⟩,
  ⟨367, 266, 6, 8, 106⟩,
  ⟨367, 288, 6, 6, 84⟩,
  ⟨367, 289, 6, 8, 106⟩,
  ⟨367, 290, 6, 8, 106⟩,
  ⟨367, 292, 6, 8, 106⟩,
  ⟨367, 293, 4, 10, 116⟩,
  ⟨367, 296, 6, 8, 106⟩,
  ⟨367, 297, 5, 10, 120⟩,
  ⟨367, 298, 5, 10, 120⟩,
  ⟨367, 320, 6, 8, 84⟩,
  ⟨367, 322, 4, 10, 106⟩,
  ⟨367, 324, 4, 10, 104⟩,
  ⟨367, 328, 6, 8, 106⟩,
  ⟨367, 330, 4, 10, 116⟩,
  ⟨368, 16, 10, 8, 40⟩,
  ⟨368, 32, 10, 10, 40⟩,
  ⟨368, 64, 10, 8, 40⟩,
  ⟨368, 80, 10, 10, 60⟩,
  ⟨368, 256, 10, 10, 40⟩,
  ⟨368, 272, 8, 10, 62⟩,
  ⟨368, 288, 8, 12, 60⟩,
  ⟨368, 320, 8, 10, 62⟩,
  ⟨368, 336, 8, 12, 66⟩]

theorem erdos1011PriceS10A6L7EdgeRange366Keys : erdos1011PriceS10A6L7EdgeRange366Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange366Domain 366 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange366Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange366Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange366 {R J : Nat}
    (hR : 366 ≤ R ∧ R < 369) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange366Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange366Keys erdos1011PriceS10A6L7EdgeRange366Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange366
