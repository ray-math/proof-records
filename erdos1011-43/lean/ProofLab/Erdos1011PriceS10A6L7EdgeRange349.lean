import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange349Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange349Table : List Erdos1011PriceWitness := [
  ⟨349, 1, 8, 6, 52⟩,
  ⟨349, 4, 8, 6, 52⟩,
  ⟨349, 5, 8, 8, 86⟩,
  ⟨349, 8, 8, 8, 52⟩,
  ⟨349, 9, 6, 8, 86⟩,
  ⟨349, 16, 8, 6, 52⟩,
  ⟨349, 17, 8, 8, 84⟩,
  ⟨349, 20, 8, 8, 84⟩,
  ⟨349, 21, 8, 8, 104⟩,
  ⟨349, 64, 8, 6, 52⟩,
  ⟨349, 68, 8, 8, 84⟩,
  ⟨349, 72, 6, 8, 86⟩,
  ⟨349, 80, 8, 8, 86⟩,
  ⟨349, 84, 8, 8, 104⟩,
  ⟨349, 256, 8, 8, 52⟩,
  ⟨349, 257, 6, 8, 86⟩,
  ⟨349, 260, 6, 8, 86⟩,
  ⟨349, 261, 6, 10, 102⟩,
  ⟨349, 264, 6, 10, 78⟩,
  ⟨349, 265, 6, 10, 94⟩,
  ⟨349, 272, 6, 8, 86⟩,
  ⟨349, 273, 6, 10, 100⟩,
  ⟨349, 276, 6, 10, 100⟩,
  ⟨349, 277, 6, 10, 106⟩,
  ⟨349, 320, 6, 8, 86⟩,
  ⟨349, 324, 6, 10, 100⟩,
  ⟨349, 328, 6, 10, 94⟩,
  ⟨349, 336, 6, 10, 102⟩,
  ⟨349, 340, 6, 10, 106⟩,
  ⟨350, 2, 8, 6, 54⟩,
  ⟨350, 4, 8, 8, 54⟩,
  ⟨350, 8, 8, 8, 54⟩,
  ⟨350, 10, 8, 8, 88⟩,
  ⟨350, 16, 8, 6, 54⟩,
  ⟨350, 18, 8, 8, 86⟩,
  ⟨350, 20, 8, 8, 88⟩,
  ⟨350, 64, 8, 4, 52⟩,
  ⟨350, 66, 8, 6, 86⟩,
  ⟨350, 68, 8, 8, 86⟩,
  ⟨350, 72, 8, 8, 86⟩,
  ⟨350, 74, 8, 8, 106⟩,
  ⟨350, 80, 8, 6, 86⟩,
  ⟨350, 82, 8, 8, 104⟩,
  ⟨350, 84, 8, 8, 106⟩,
  ⟨350, 256, 8, 8, 54⟩,
  ⟨350, 258, 8, 8, 88⟩,
  ⟨350, 260, 6, 10, 86⟩,
  ⟨350, 264, 6, 10, 86⟩,
  ⟨350, 266, 6, 10, 102⟩,
  ⟨350, 272, 8, 8, 88⟩,
  ⟨350, 274, 8, 10, 106⟩,
  ⟨350, 276, 6, 10, 102⟩,
  ⟨350, 320, 8, 8, 86⟩,
  ⟨350, 322, 8, 8, 106⟩,
  ⟨350, 324, 6, 10, 102⟩,
  ⟨350, 328, 6, 10, 102⟩,
  ⟨350, 330, 6, 10, 108⟩,
  ⟨350, 336, 8, 8, 106⟩,
  ⟨350, 338, 8, 10, 110⟩,
  ⟨350, 340, 6, 10, 108⟩]

theorem erdos1011PriceS10A6L7EdgeRange349Keys : erdos1011PriceS10A6L7EdgeRange349Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange349Domain 349 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange349Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange349Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange349 {R J : Nat}
    (hR : 349 ≤ R ∧ R < 351) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange349Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange349Keys erdos1011PriceS10A6L7EdgeRange349Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange349
