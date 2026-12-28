import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange909Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange909Table : List Erdos1011PriceWitness := [
  ⟨909, 1, 8, 4, 52⟩,
  ⟨909, 4, 8, 6, 54⟩,
  ⟨909, 5, 8, 6, 86⟩,
  ⟨909, 8, 8, 6, 54⟩,
  ⟨909, 9, 8, 6, 86⟩,
  ⟨909, 128, 8, 8, 54⟩,
  ⟨909, 129, 8, 8, 86⟩,
  ⟨909, 132, 8, 8, 88⟩,
  ⟨909, 133, 8, 8, 106⟩,
  ⟨909, 136, 8, 8, 88⟩,
  ⟨909, 137, 8, 8, 106⟩,
  ⟨909, 256, 8, 8, 54⟩,
  ⟨909, 257, 8, 8, 86⟩,
  ⟨909, 260, 8, 8, 88⟩,
  ⟨909, 261, 8, 8, 106⟩,
  ⟨909, 264, 8, 8, 88⟩,
  ⟨909, 265, 8, 8, 106⟩,
  ⟨909, 384, 6, 10, 86⟩,
  ⟨909, 385, 6, 10, 102⟩,
  ⟨909, 388, 6, 10, 102⟩,
  ⟨909, 389, 6, 10, 108⟩,
  ⟨909, 392, 6, 10, 102⟩,
  ⟨909, 393, 6, 10, 108⟩,
  ⟨909, 512, 8, 8, 54⟩,
  ⟨909, 513, 8, 8, 86⟩,
  ⟨909, 516, 8, 8, 88⟩,
  ⟨909, 517, 8, 8, 106⟩,
  ⟨909, 520, 8, 8, 88⟩,
  ⟨909, 521, 8, 8, 106⟩,
  ⟨909, 640, 6, 10, 86⟩,
  ⟨909, 641, 6, 10, 102⟩,
  ⟨909, 644, 6, 10, 102⟩,
  ⟨909, 645, 6, 10, 108⟩,
  ⟨909, 648, 6, 10, 102⟩,
  ⟨909, 649, 6, 10, 108⟩,
  ⟨909, 768, 6, 10, 86⟩,
  ⟨909, 769, 6, 10, 102⟩,
  ⟨909, 772, 6, 10, 102⟩,
  ⟨909, 773, 6, 10, 108⟩,
  ⟨909, 776, 6, 10, 102⟩,
  ⟨909, 777, 6, 10, 108⟩,
  ⟨909, 896, 4, 12, 94⟩,
  ⟨909, 897, 4, 12, 100⟩,
  ⟨909, 900, 4, 12, 92⟩,
  ⟨909, 901, 4, 12, 90⟩,
  ⟨909, 904, 4, 12, 92⟩,
  ⟨909, 905, 4, 12, 90⟩]

theorem erdos1011PriceS10A6L5StarRange909Keys : erdos1011PriceS10A6L5StarRange909Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange909Domain 909 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange909Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange909Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange909 {R J : Nat}
    (hR : 909 ≤ R ∧ R < 910) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange909Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange909Keys erdos1011PriceS10A6L5StarRange909Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange909
