import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange510J0Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 322))
def erdos1011PriceS9A6L5EdgeRange510J0Table : List Erdos1011PriceWitness := [
  ⟨510, 2, 3, 1, 29⟩,
  ⟨510, 4, 3, 3, 30⟩,
  ⟨510, 8, 3, 3, 30⟩,
  ⟨510, 10, 3, 3, 49⟩,
  ⟨510, 16, 3, 1, 29⟩,
  ⟨510, 18, 3, 3, 49⟩,
  ⟨510, 20, 3, 3, 49⟩,
  ⟨510, 32, 3, 3, 30⟩,
  ⟨510, 34, 3, 3, 49⟩,
  ⟨510, 36, 3, 5, 51⟩,
  ⟨510, 40, 3, 5, 51⟩,
  ⟨510, 42, 3, 5, 66⟩,
  ⟨510, 48, 3, 3, 49⟩,
  ⟨510, 50, 3, 5, 66⟩,
  ⟨510, 52, 3, 5, 66⟩,
  ⟨510, 64, 3, 3, 30⟩,
  ⟨510, 66, 3, 3, 49⟩,
  ⟨510, 68, 3, 5, 51⟩,
  ⟨510, 72, 3, 5, 51⟩,
  ⟨510, 74, 3, 5, 66⟩,
  ⟨510, 80, 3, 3, 49⟩,
  ⟨510, 82, 3, 5, 66⟩,
  ⟨510, 84, 3, 5, 66⟩,
  ⟨510, 96, 3, 5, 51⟩,
  ⟨510, 98, 3, 5, 66⟩,
  ⟨510, 100, 2, 8, 68⟩,
  ⟨510, 104, 2, 8, 68⟩,
  ⟨510, 106, 2, 8, 78⟩,
  ⟨510, 112, 3, 5, 66⟩,
  ⟨510, 114, 3, 6, 80⟩,
  ⟨510, 116, 2, 8, 78⟩,
  ⟨510, 128, 3, 3, 30⟩,
  ⟨510, 130, 3, 3, 49⟩,
  ⟨510, 132, 3, 5, 51⟩,
  ⟨510, 136, 3, 5, 51⟩,
  ⟨510, 138, 3, 5, 66⟩,
  ⟨510, 144, 3, 3, 49⟩,
  ⟨510, 146, 3, 5, 66⟩,
  ⟨510, 148, 3, 5, 66⟩,
  ⟨510, 160, 3, 5, 51⟩,
  ⟨510, 162, 3, 5, 66⟩,
  ⟨510, 164, 2, 8, 68⟩,
  ⟨510, 168, 2, 8, 68⟩,
  ⟨510, 170, 2, 8, 78⟩,
  ⟨510, 176, 3, 5, 66⟩,
  ⟨510, 178, 3, 6, 80⟩,
  ⟨510, 180, 2, 8, 78⟩,
  ⟨510, 192, 3, 5, 51⟩,
  ⟨510, 194, 3, 5, 66⟩,
  ⟨510, 196, 2, 8, 68⟩,
  ⟨510, 200, 2, 8, 68⟩,
  ⟨510, 202, 2, 8, 78⟩,
  ⟨510, 208, 3, 5, 66⟩,
  ⟨510, 210, 3, 6, 80⟩,
  ⟨510, 212, 2, 8, 78⟩,
  ⟨510, 224, 2, 8, 64⟩,
  ⟨510, 226, 2, 8, 74⟩,
  ⟨510, 228, 2, 8, 74⟩,
  ⟨510, 232, 2, 8, 74⟩,
  ⟨510, 234, 2, 8, 84⟩,
  ⟨510, 240, 2, 8, 74⟩,
  ⟨510, 242, 2, 8, 84⟩,
  ⟨510, 244, 2, 8, 84⟩,
  ⟨510, 256, 3, 3, 30⟩,
  ⟨510, 258, 3, 3, 49⟩,
  ⟨510, 260, 3, 5, 51⟩,
  ⟨510, 264, 3, 5, 51⟩,
  ⟨510, 266, 3, 5, 66⟩,
  ⟨510, 272, 3, 3, 49⟩,
  ⟨510, 274, 3, 5, 66⟩,
  ⟨510, 276, 3, 5, 66⟩,
  ⟨510, 288, 3, 5, 51⟩,
  ⟨510, 290, 3, 5, 66⟩,
  ⟨510, 292, 2, 8, 68⟩,
  ⟨510, 296, 2, 8, 68⟩,
  ⟨510, 298, 2, 8, 78⟩,
  ⟨510, 304, 3, 5, 66⟩,
  ⟨510, 306, 3, 6, 80⟩,
  ⟨510, 308, 2, 8, 78⟩,
  ⟨510, 320, 3, 5, 51⟩]

theorem erdos1011PriceS9A6L5EdgeRange510J0Keys : erdos1011PriceS9A6L5EdgeRange510J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange510J0Domain 510 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange510J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange510J0Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange510J0 {R J : Nat}
    (hR : 510 ≤ R ∧ R < 511) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hJrange : 0 ≤ J ∧ J < 322)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange510J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange510J0Keys erdos1011PriceS9A6L5EdgeRange510J0Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange510J0
