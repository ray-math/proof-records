import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange479J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 464))
def erdos1011PriceS10A6L7EdgeRange479J0Table : List Erdos1011PriceWitness := [
  ⟨479, 1, 4, 4, 44⟩,
  ⟨479, 2, 4, 4, 44⟩,
  ⟨479, 4, 4, 4, 44⟩,
  ⟨479, 5, 4, 6, 70⟩,
  ⟨479, 8, 4, 4, 44⟩,
  ⟨479, 9, 4, 6, 70⟩,
  ⟨479, 10, 4, 6, 70⟩,
  ⟨479, 16, 4, 2, 44⟩,
  ⟨479, 17, 4, 4, 70⟩,
  ⟨479, 18, 4, 4, 70⟩,
  ⟨479, 20, 4, 4, 70⟩,
  ⟨479, 21, 4, 6, 90⟩,
  ⟨479, 64, 4, 2, 44⟩,
  ⟨479, 66, 4, 4, 70⟩,
  ⟨479, 68, 4, 4, 70⟩,
  ⟨479, 72, 4, 4, 70⟩,
  ⟨479, 74, 4, 6, 90⟩,
  ⟨479, 80, 4, 4, 70⟩,
  ⟨479, 82, 4, 6, 90⟩,
  ⟨479, 84, 4, 6, 90⟩,
  ⟨479, 128, 4, 4, 44⟩,
  ⟨479, 129, 4, 6, 70⟩,
  ⟨479, 130, 4, 6, 70⟩,
  ⟨479, 132, 4, 6, 70⟩,
  ⟨479, 133, 4, 8, 92⟩,
  ⟨479, 136, 4, 6, 70⟩,
  ⟨479, 137, 4, 8, 92⟩,
  ⟨479, 138, 4, 8, 92⟩,
  ⟨479, 144, 4, 4, 70⟩,
  ⟨479, 145, 4, 6, 90⟩,
  ⟨479, 146, 4, 6, 90⟩,
  ⟨479, 148, 4, 6, 90⟩,
  ⟨479, 149, 4, 8, 106⟩,
  ⟨479, 192, 4, 4, 70⟩,
  ⟨479, 194, 4, 6, 90⟩,
  ⟨479, 196, 4, 6, 90⟩,
  ⟨479, 200, 4, 6, 90⟩,
  ⟨479, 202, 4, 8, 106⟩,
  ⟨479, 208, 4, 6, 90⟩,
  ⟨479, 210, 4, 8, 106⟩,
  ⟨479, 212, 4, 8, 106⟩,
  ⟨479, 256, 4, 4, 44⟩,
  ⟨479, 257, 4, 6, 70⟩,
  ⟨479, 258, 4, 6, 70⟩,
  ⟨479, 260, 4, 6, 70⟩,
  ⟨479, 261, 4, 8, 92⟩,
  ⟨479, 264, 4, 6, 70⟩,
  ⟨479, 265, 4, 8, 92⟩,
  ⟨479, 266, 4, 8, 92⟩,
  ⟨479, 272, 4, 4, 70⟩,
  ⟨479, 273, 4, 6, 90⟩,
  ⟨479, 274, 4, 6, 90⟩,
  ⟨479, 276, 4, 6, 90⟩,
  ⟨479, 277, 4, 8, 106⟩,
  ⟨479, 320, 4, 4, 70⟩,
  ⟨479, 322, 4, 6, 90⟩,
  ⟨479, 324, 4, 6, 90⟩,
  ⟨479, 328, 4, 6, 90⟩,
  ⟨479, 330, 4, 8, 106⟩,
  ⟨479, 336, 4, 6, 90⟩,
  ⟨479, 338, 4, 8, 106⟩,
  ⟨479, 340, 4, 8, 106⟩,
  ⟨479, 384, 4, 6, 70⟩,
  ⟨479, 385, 3, 8, 92⟩,
  ⟨479, 386, 4, 8, 92⟩,
  ⟨479, 388, 4, 8, 92⟩,
  ⟨479, 389, 3, 10, 104⟩,
  ⟨479, 392, 3, 8, 92⟩,
  ⟨479, 393, 3, 10, 102⟩,
  ⟨479, 394, 3, 10, 104⟩,
  ⟨479, 400, 4, 6, 90⟩,
  ⟨479, 401, 3, 9, 104⟩,
  ⟨479, 402, 3, 8, 106⟩,
  ⟨479, 404, 3, 9, 106⟩,
  ⟨479, 405, 3, 10, 112⟩,
  ⟨479, 448, 4, 6, 90⟩,
  ⟨479, 450, 3, 9, 106⟩,
  ⟨479, 452, 3, 8, 106⟩,
  ⟨479, 456, 3, 9, 104⟩,
  ⟨479, 458, 3, 10, 112⟩]

theorem erdos1011PriceS10A6L7EdgeRange479J0Keys : erdos1011PriceS10A6L7EdgeRange479J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange479J0Domain 479 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange479J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange479J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange479J0 {R J : Nat}
    (hR : 479 ≤ R ∧ R < 480) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 464)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange479J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange479J0Keys erdos1011PriceS10A6L7EdgeRange479J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange479J0
