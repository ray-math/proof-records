import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange975J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 641))
def erdos1011PriceS10A7L5EdgeRange975J0Table : List Erdos1011PriceWitness := [
  ⟨975, 1, 4, 2, 44⟩,
  ⟨975, 2, 4, 4, 44⟩,
  ⟨975, 4, 4, 4, 44⟩,
  ⟨975, 5, 4, 4, 70⟩,
  ⟨975, 8, 4, 2, 44⟩,
  ⟨975, 9, 4, 4, 70⟩,
  ⟨975, 10, 4, 4, 70⟩,
  ⟨975, 64, 4, 4, 44⟩,
  ⟨975, 65, 4, 4, 70⟩,
  ⟨975, 66, 4, 6, 70⟩,
  ⟨975, 68, 4, 6, 70⟩,
  ⟨975, 69, 4, 6, 90⟩,
  ⟨975, 72, 4, 4, 70⟩,
  ⟨975, 73, 4, 6, 90⟩,
  ⟨975, 74, 4, 6, 90⟩,
  ⟨975, 128, 4, 4, 44⟩,
  ⟨975, 129, 4, 4, 70⟩,
  ⟨975, 130, 4, 6, 70⟩,
  ⟨975, 132, 4, 6, 70⟩,
  ⟨975, 133, 4, 6, 90⟩,
  ⟨975, 136, 4, 4, 70⟩,
  ⟨975, 137, 4, 6, 90⟩,
  ⟨975, 138, 4, 6, 90⟩,
  ⟨975, 192, 4, 6, 70⟩,
  ⟨975, 193, 4, 6, 90⟩,
  ⟨975, 194, 4, 8, 92⟩,
  ⟨975, 196, 4, 8, 92⟩,
  ⟨975, 197, 4, 8, 106⟩,
  ⟨975, 200, 4, 6, 90⟩,
  ⟨975, 201, 4, 8, 106⟩,
  ⟨975, 202, 4, 8, 106⟩,
  ⟨975, 256, 4, 4, 44⟩,
  ⟨975, 257, 4, 4, 70⟩,
  ⟨975, 258, 4, 6, 70⟩,
  ⟨975, 260, 4, 6, 70⟩,
  ⟨975, 261, 4, 6, 90⟩,
  ⟨975, 264, 4, 4, 70⟩,
  ⟨975, 265, 4, 6, 90⟩,
  ⟨975, 266, 4, 6, 90⟩,
  ⟨975, 320, 4, 6, 70⟩,
  ⟨975, 321, 4, 6, 90⟩,
  ⟨975, 322, 4, 8, 92⟩,
  ⟨975, 324, 4, 8, 92⟩,
  ⟨975, 325, 4, 8, 106⟩,
  ⟨975, 328, 4, 6, 90⟩,
  ⟨975, 329, 4, 8, 106⟩,
  ⟨975, 330, 4, 8, 106⟩,
  ⟨975, 384, 4, 6, 70⟩,
  ⟨975, 385, 4, 6, 90⟩,
  ⟨975, 386, 4, 8, 92⟩,
  ⟨975, 388, 4, 8, 92⟩,
  ⟨975, 389, 4, 8, 106⟩,
  ⟨975, 392, 4, 6, 90⟩,
  ⟨975, 393, 4, 8, 106⟩,
  ⟨975, 394, 4, 8, 106⟩,
  ⟨975, 448, 4, 8, 92⟩,
  ⟨975, 449, 3, 9, 106⟩,
  ⟨975, 450, 3, 10, 105⟩,
  ⟨975, 452, 3, 10, 105⟩,
  ⟨975, 453, 3, 10, 114⟩,
  ⟨975, 456, 3, 9, 106⟩,
  ⟨975, 457, 3, 10, 117⟩,
  ⟨975, 458, 3, 10, 114⟩,
  ⟨975, 512, 4, 4, 44⟩,
  ⟨975, 513, 4, 4, 70⟩,
  ⟨975, 514, 4, 6, 70⟩,
  ⟨975, 516, 4, 6, 70⟩,
  ⟨975, 517, 4, 6, 90⟩,
  ⟨975, 520, 4, 4, 70⟩,
  ⟨975, 521, 4, 6, 90⟩,
  ⟨975, 522, 4, 6, 90⟩,
  ⟨975, 576, 4, 6, 70⟩,
  ⟨975, 577, 4, 6, 90⟩,
  ⟨975, 578, 4, 8, 92⟩,
  ⟨975, 580, 4, 8, 92⟩,
  ⟨975, 581, 4, 8, 106⟩,
  ⟨975, 584, 4, 6, 90⟩,
  ⟨975, 585, 4, 8, 106⟩,
  ⟨975, 586, 4, 8, 106⟩,
  ⟨975, 640, 4, 6, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange975J0Keys : erdos1011PriceS10A7L5EdgeRange975J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange975J0Domain 975 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange975J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange975J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange975J0 {R J : Nat}
    (hR : 975 ≤ R ∧ R < 976) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 641)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange975J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange975J0Keys erdos1011PriceS10A7L5EdgeRange975J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange975J0
