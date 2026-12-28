import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange349Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange349Table : List Erdos1011PriceWitness := [
  ⟨349, 1, 8, 6, 56⟩,
  ⟨349, 4, 8, 6, 56⟩,
  ⟨349, 5, 8, 8, 90⟩,
  ⟨349, 8, 8, 8, 56⟩,
  ⟨349, 9, 8, 8, 90⟩,
  ⟨349, 16, 8, 8, 56⟩,
  ⟨349, 20, 8, 8, 90⟩,
  ⟨349, 64, 8, 8, 56⟩,
  ⟨349, 65, 8, 8, 90⟩,
  ⟨349, 68, 8, 8, 90⟩,
  ⟨349, 69, 8, 10, 110⟩,
  ⟨349, 72, 8, 10, 90⟩,
  ⟨349, 73, 8, 10, 110⟩,
  ⟨349, 80, 8, 10, 90⟩,
  ⟨349, 84, 8, 10, 110⟩,
  ⟨349, 256, 8, 8, 56⟩,
  ⟨349, 257, 8, 8, 90⟩,
  ⟨349, 260, 8, 8, 90⟩,
  ⟨349, 261, 8, 10, 110⟩,
  ⟨349, 264, 8, 10, 90⟩,
  ⟨349, 265, 8, 10, 110⟩,
  ⟨349, 272, 8, 10, 90⟩,
  ⟨349, 276, 8, 10, 110⟩,
  ⟨349, 320, 8, 10, 90⟩,
  ⟨349, 321, 8, 10, 110⟩,
  ⟨349, 324, 8, 10, 110⟩,
  ⟨349, 325, 8, 12, 116⟩,
  ⟨349, 328, 6, 12, 106⟩,
  ⟨349, 329, 6, 12, 110⟩,
  ⟨349, 336, 6, 12, 106⟩,
  ⟨349, 340, 6, 12, 110⟩,
  ⟨350, 2, 8, 6, 56⟩,
  ⟨350, 4, 8, 8, 56⟩,
  ⟨350, 8, 8, 8, 56⟩,
  ⟨350, 10, 8, 8, 90⟩,
  ⟨350, 16, 8, 6, 56⟩,
  ⟨350, 18, 8, 8, 90⟩,
  ⟨350, 20, 8, 8, 90⟩,
  ⟨350, 64, 8, 8, 56⟩,
  ⟨350, 66, 8, 8, 90⟩,
  ⟨350, 68, 8, 10, 90⟩,
  ⟨350, 72, 8, 10, 90⟩,
  ⟨350, 74, 8, 10, 110⟩,
  ⟨350, 80, 8, 8, 90⟩,
  ⟨350, 82, 8, 10, 110⟩,
  ⟨350, 84, 8, 10, 110⟩,
  ⟨350, 256, 8, 8, 56⟩,
  ⟨350, 258, 8, 8, 90⟩,
  ⟨350, 260, 8, 10, 90⟩,
  ⟨350, 264, 8, 10, 90⟩,
  ⟨350, 266, 8, 10, 110⟩,
  ⟨350, 272, 8, 8, 90⟩,
  ⟨350, 274, 8, 10, 110⟩,
  ⟨350, 276, 8, 10, 110⟩,
  ⟨350, 320, 8, 10, 90⟩,
  ⟨350, 322, 8, 10, 110⟩,
  ⟨350, 324, 6, 12, 106⟩,
  ⟨350, 328, 6, 12, 106⟩,
  ⟨350, 330, 6, 12, 110⟩,
  ⟨350, 336, 8, 10, 110⟩,
  ⟨350, 338, 8, 12, 116⟩,
  ⟨350, 340, 6, 12, 110⟩]

theorem erdos1011PriceS10A6L5StarRange349Keys : erdos1011PriceS10A6L5StarRange349Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange349Domain 349 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange349Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange349Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange349 {R J : Nat}
    (hR : 349 ≤ R ∧ R < 351) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange349Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange349Keys erdos1011PriceS10A6L5StarRange349Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange349
