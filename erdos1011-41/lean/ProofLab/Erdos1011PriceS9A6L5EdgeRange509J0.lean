import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange509J0Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 321))
def erdos1011PriceS9A6L5EdgeRange509J0Table : List Erdos1011PriceWitness := [
  ⟨509, 1, 3, 1, 29⟩,
  ⟨509, 4, 3, 1, 29⟩,
  ⟨509, 5, 3, 3, 49⟩,
  ⟨509, 8, 3, 3, 30⟩,
  ⟨509, 9, 3, 3, 49⟩,
  ⟨509, 16, 3, 3, 30⟩,
  ⟨509, 20, 3, 3, 49⟩,
  ⟨509, 32, 3, 3, 30⟩,
  ⟨509, 33, 3, 3, 49⟩,
  ⟨509, 36, 3, 3, 49⟩,
  ⟨509, 37, 3, 5, 66⟩,
  ⟨509, 40, 3, 5, 51⟩,
  ⟨509, 41, 3, 5, 66⟩,
  ⟨509, 48, 3, 5, 51⟩,
  ⟨509, 52, 3, 5, 66⟩,
  ⟨509, 64, 3, 3, 30⟩,
  ⟨509, 65, 3, 3, 49⟩,
  ⟨509, 68, 3, 3, 49⟩,
  ⟨509, 69, 3, 5, 66⟩,
  ⟨509, 72, 3, 5, 51⟩,
  ⟨509, 73, 3, 5, 66⟩,
  ⟨509, 80, 3, 5, 51⟩,
  ⟨509, 84, 3, 5, 66⟩,
  ⟨509, 96, 3, 5, 51⟩,
  ⟨509, 97, 3, 5, 66⟩,
  ⟨509, 100, 3, 5, 66⟩,
  ⟨509, 101, 3, 6, 80⟩,
  ⟨509, 104, 2, 8, 68⟩,
  ⟨509, 105, 2, 8, 78⟩,
  ⟨509, 112, 2, 8, 68⟩,
  ⟨509, 116, 2, 8, 78⟩,
  ⟨509, 128, 3, 3, 30⟩,
  ⟨509, 129, 3, 3, 49⟩,
  ⟨509, 132, 3, 3, 49⟩,
  ⟨509, 133, 3, 5, 66⟩,
  ⟨509, 136, 3, 5, 51⟩,
  ⟨509, 137, 3, 5, 66⟩,
  ⟨509, 144, 3, 5, 51⟩,
  ⟨509, 148, 3, 5, 66⟩,
  ⟨509, 160, 3, 5, 51⟩,
  ⟨509, 161, 3, 5, 66⟩,
  ⟨509, 164, 3, 5, 66⟩,
  ⟨509, 165, 3, 6, 80⟩,
  ⟨509, 168, 2, 8, 68⟩,
  ⟨509, 169, 2, 8, 78⟩,
  ⟨509, 176, 2, 8, 68⟩,
  ⟨509, 180, 2, 8, 78⟩,
  ⟨509, 192, 3, 5, 51⟩,
  ⟨509, 193, 3, 5, 66⟩,
  ⟨509, 196, 3, 5, 66⟩,
  ⟨509, 197, 3, 6, 80⟩,
  ⟨509, 200, 2, 8, 68⟩,
  ⟨509, 201, 2, 8, 78⟩,
  ⟨509, 208, 2, 8, 68⟩,
  ⟨509, 212, 2, 8, 78⟩,
  ⟨509, 224, 2, 8, 64⟩,
  ⟨509, 225, 2, 8, 74⟩,
  ⟨509, 228, 2, 8, 74⟩,
  ⟨509, 229, 2, 8, 84⟩,
  ⟨509, 232, 2, 8, 74⟩,
  ⟨509, 233, 2, 8, 84⟩,
  ⟨509, 240, 2, 8, 74⟩,
  ⟨509, 244, 2, 8, 84⟩,
  ⟨509, 256, 3, 3, 30⟩,
  ⟨509, 257, 3, 3, 49⟩,
  ⟨509, 260, 3, 3, 49⟩,
  ⟨509, 261, 3, 5, 66⟩,
  ⟨509, 264, 3, 5, 51⟩,
  ⟨509, 265, 3, 5, 66⟩,
  ⟨509, 272, 3, 5, 51⟩,
  ⟨509, 276, 3, 5, 66⟩,
  ⟨509, 288, 3, 5, 51⟩,
  ⟨509, 289, 3, 5, 66⟩,
  ⟨509, 292, 3, 5, 66⟩,
  ⟨509, 293, 3, 6, 80⟩,
  ⟨509, 296, 2, 8, 68⟩,
  ⟨509, 297, 2, 8, 78⟩,
  ⟨509, 304, 2, 8, 68⟩,
  ⟨509, 308, 2, 8, 78⟩,
  ⟨509, 320, 3, 5, 51⟩]

theorem erdos1011PriceS9A6L5EdgeRange509J0Keys : erdos1011PriceS9A6L5EdgeRange509J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange509J0Domain 509 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange509J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange509J0Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange509J0 {R J : Nat}
    (hR : 509 ≤ R ∧ R < 510) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hJrange : 0 ≤ J ∧ J < 321)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange509J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange509J0Keys erdos1011PriceS9A6L5EdgeRange509J0Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange509J0
