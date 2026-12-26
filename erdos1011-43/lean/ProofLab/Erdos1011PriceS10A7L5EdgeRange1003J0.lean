import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange1003J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 424))
def erdos1011PriceS10A7L5EdgeRange1003J0Table : List Erdos1011PriceWitness := [
  ⟨1003, 1, 4, 2, 42⟩,
  ⟨1003, 2, 4, 2, 42⟩,
  ⟨1003, 8, 4, 0, 40⟩,
  ⟨1003, 9, 4, 2, 66⟩,
  ⟨1003, 10, 4, 2, 66⟩,
  ⟨1003, 32, 4, 4, 42⟩,
  ⟨1003, 33, 4, 4, 68⟩,
  ⟨1003, 34, 4, 4, 68⟩,
  ⟨1003, 40, 4, 4, 66⟩,
  ⟨1003, 41, 4, 4, 86⟩,
  ⟨1003, 42, 4, 4, 86⟩,
  ⟨1003, 64, 4, 4, 42⟩,
  ⟨1003, 65, 4, 4, 68⟩,
  ⟨1003, 66, 4, 4, 68⟩,
  ⟨1003, 72, 4, 4, 66⟩,
  ⟨1003, 73, 4, 4, 86⟩,
  ⟨1003, 74, 4, 4, 86⟩,
  ⟨1003, 96, 4, 6, 68⟩,
  ⟨1003, 97, 4, 6, 88⟩,
  ⟨1003, 98, 4, 6, 88⟩,
  ⟨1003, 104, 4, 6, 86⟩,
  ⟨1003, 105, 4, 6, 100⟩,
  ⟨1003, 106, 4, 6, 100⟩,
  ⟨1003, 128, 4, 4, 42⟩,
  ⟨1003, 129, 4, 4, 68⟩,
  ⟨1003, 130, 4, 4, 68⟩,
  ⟨1003, 136, 4, 4, 66⟩,
  ⟨1003, 137, 4, 4, 86⟩,
  ⟨1003, 138, 4, 4, 86⟩,
  ⟨1003, 160, 4, 6, 68⟩,
  ⟨1003, 161, 4, 6, 88⟩,
  ⟨1003, 162, 4, 6, 88⟩,
  ⟨1003, 168, 4, 6, 86⟩,
  ⟨1003, 169, 4, 6, 100⟩,
  ⟨1003, 170, 4, 6, 100⟩,
  ⟨1003, 192, 4, 6, 68⟩,
  ⟨1003, 193, 4, 6, 88⟩,
  ⟨1003, 194, 4, 6, 88⟩,
  ⟨1003, 200, 4, 6, 86⟩,
  ⟨1003, 201, 4, 6, 100⟩,
  ⟨1003, 202, 4, 6, 100⟩,
  ⟨1003, 224, 3, 8, 87⟩,
  ⟨1003, 225, 3, 9, 99⟩,
  ⟨1003, 226, 3, 9, 99⟩,
  ⟨1003, 232, 3, 8, 98⟩,
  ⟨1003, 233, 3, 9, 106⟩,
  ⟨1003, 234, 3, 9, 106⟩,
  ⟨1003, 256, 4, 4, 42⟩,
  ⟨1003, 257, 4, 4, 68⟩,
  ⟨1003, 258, 4, 4, 68⟩,
  ⟨1003, 264, 4, 4, 66⟩,
  ⟨1003, 265, 4, 4, 86⟩,
  ⟨1003, 266, 4, 4, 86⟩,
  ⟨1003, 288, 4, 6, 68⟩,
  ⟨1003, 289, 4, 6, 88⟩,
  ⟨1003, 290, 4, 6, 88⟩,
  ⟨1003, 296, 4, 6, 86⟩,
  ⟨1003, 297, 4, 6, 100⟩,
  ⟨1003, 298, 4, 6, 100⟩,
  ⟨1003, 320, 4, 6, 68⟩,
  ⟨1003, 321, 4, 6, 88⟩,
  ⟨1003, 322, 4, 6, 88⟩,
  ⟨1003, 328, 4, 6, 86⟩,
  ⟨1003, 329, 4, 6, 100⟩,
  ⟨1003, 330, 4, 6, 100⟩,
  ⟨1003, 352, 3, 8, 87⟩,
  ⟨1003, 353, 3, 9, 99⟩,
  ⟨1003, 354, 3, 9, 99⟩,
  ⟨1003, 360, 3, 8, 98⟩,
  ⟨1003, 361, 3, 9, 106⟩,
  ⟨1003, 362, 3, 9, 106⟩,
  ⟨1003, 384, 4, 6, 68⟩,
  ⟨1003, 385, 4, 6, 88⟩,
  ⟨1003, 386, 4, 6, 88⟩,
  ⟨1003, 392, 4, 6, 86⟩,
  ⟨1003, 393, 4, 6, 100⟩,
  ⟨1003, 394, 4, 6, 100⟩,
  ⟨1003, 416, 3, 8, 87⟩,
  ⟨1003, 417, 3, 9, 99⟩,
  ⟨1003, 418, 3, 9, 99⟩]

theorem erdos1011PriceS10A7L5EdgeRange1003J0Keys : erdos1011PriceS10A7L5EdgeRange1003J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange1003J0Domain 1003 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange1003J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange1003J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange1003J0 {R J : Nat}
    (hR : 1003 ≤ R ∧ R < 1004) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 424)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange1003J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange1003J0Keys erdos1011PriceS10A7L5EdgeRange1003J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange1003J0
