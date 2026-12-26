import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange503J0Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 321))
def erdos1011PriceS9A6L5EdgeRange503J0Table : List Erdos1011PriceWitness := [
  ⟨503, 1, 3, 3, 30⟩,
  ⟨503, 2, 3, 3, 30⟩,
  ⟨503, 4, 3, 1, 29⟩,
  ⟨503, 5, 3, 3, 49⟩,
  ⟨503, 16, 3, 1, 29⟩,
  ⟨503, 18, 3, 3, 49⟩,
  ⟨503, 20, 3, 3, 49⟩,
  ⟨503, 32, 3, 3, 30⟩,
  ⟨503, 33, 3, 5, 51⟩,
  ⟨503, 34, 3, 5, 51⟩,
  ⟨503, 36, 3, 3, 49⟩,
  ⟨503, 37, 3, 5, 66⟩,
  ⟨503, 48, 3, 3, 49⟩,
  ⟨503, 50, 3, 5, 66⟩,
  ⟨503, 52, 3, 5, 66⟩,
  ⟨503, 64, 3, 3, 30⟩,
  ⟨503, 65, 3, 5, 51⟩,
  ⟨503, 66, 3, 5, 51⟩,
  ⟨503, 68, 3, 3, 49⟩,
  ⟨503, 69, 3, 5, 66⟩,
  ⟨503, 80, 3, 3, 49⟩,
  ⟨503, 82, 3, 5, 66⟩,
  ⟨503, 84, 3, 5, 66⟩,
  ⟨503, 96, 3, 5, 51⟩,
  ⟨503, 97, 2, 8, 68⟩,
  ⟨503, 98, 2, 8, 68⟩,
  ⟨503, 100, 3, 5, 66⟩,
  ⟨503, 101, 2, 8, 78⟩,
  ⟨503, 112, 3, 5, 66⟩,
  ⟨503, 114, 2, 8, 78⟩,
  ⟨503, 116, 3, 6, 80⟩,
  ⟨503, 128, 3, 3, 30⟩,
  ⟨503, 129, 3, 5, 51⟩,
  ⟨503, 130, 3, 5, 51⟩,
  ⟨503, 132, 3, 3, 49⟩,
  ⟨503, 133, 3, 5, 66⟩,
  ⟨503, 144, 3, 3, 49⟩,
  ⟨503, 146, 3, 5, 66⟩,
  ⟨503, 148, 3, 5, 66⟩,
  ⟨503, 160, 3, 5, 51⟩,
  ⟨503, 161, 2, 8, 68⟩,
  ⟨503, 162, 2, 8, 68⟩,
  ⟨503, 164, 3, 5, 66⟩,
  ⟨503, 165, 2, 8, 78⟩,
  ⟨503, 176, 3, 5, 66⟩,
  ⟨503, 178, 2, 8, 78⟩,
  ⟨503, 180, 3, 6, 80⟩,
  ⟨503, 192, 3, 5, 51⟩,
  ⟨503, 193, 2, 8, 68⟩,
  ⟨503, 194, 2, 8, 68⟩,
  ⟨503, 196, 3, 5, 66⟩,
  ⟨503, 197, 2, 8, 78⟩,
  ⟨503, 208, 3, 5, 66⟩,
  ⟨503, 210, 2, 8, 78⟩,
  ⟨503, 212, 3, 6, 80⟩,
  ⟨503, 224, 2, 8, 64⟩,
  ⟨503, 225, 2, 8, 74⟩,
  ⟨503, 226, 2, 8, 74⟩,
  ⟨503, 228, 2, 8, 74⟩,
  ⟨503, 229, 2, 8, 84⟩,
  ⟨503, 240, 2, 8, 74⟩,
  ⟨503, 242, 2, 8, 84⟩,
  ⟨503, 244, 2, 8, 84⟩,
  ⟨503, 256, 3, 3, 30⟩,
  ⟨503, 257, 3, 5, 51⟩,
  ⟨503, 258, 3, 5, 51⟩,
  ⟨503, 260, 3, 3, 49⟩,
  ⟨503, 261, 3, 5, 66⟩,
  ⟨503, 272, 3, 3, 49⟩,
  ⟨503, 274, 3, 5, 66⟩,
  ⟨503, 276, 3, 5, 66⟩,
  ⟨503, 288, 3, 5, 51⟩,
  ⟨503, 289, 2, 8, 68⟩,
  ⟨503, 290, 2, 8, 68⟩,
  ⟨503, 292, 3, 5, 66⟩,
  ⟨503, 293, 2, 8, 78⟩,
  ⟨503, 304, 3, 5, 66⟩,
  ⟨503, 306, 2, 8, 78⟩,
  ⟨503, 308, 3, 6, 80⟩,
  ⟨503, 320, 3, 5, 51⟩]

theorem erdos1011PriceS9A6L5EdgeRange503J0Keys : erdos1011PriceS9A6L5EdgeRange503J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange503J0Domain 503 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange503J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange503J0Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange503J0 {R J : Nat}
    (hR : 503 ≤ R ∧ R < 504) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hJrange : 0 ≤ J ∧ J < 321)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange503J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange503J0Keys erdos1011PriceS9A6L5EdgeRange503J0Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange503J0
