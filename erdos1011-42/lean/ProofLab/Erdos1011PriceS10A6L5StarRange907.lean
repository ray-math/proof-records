import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange907Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange907Table : List Erdos1011PriceWitness := [
  ⟨907, 1, 8, 6, 54⟩,
  ⟨907, 2, 8, 6, 54⟩,
  ⟨907, 8, 8, 4, 52⟩,
  ⟨907, 9, 8, 6, 86⟩,
  ⟨907, 10, 8, 6, 86⟩,
  ⟨907, 128, 8, 8, 54⟩,
  ⟨907, 129, 8, 8, 88⟩,
  ⟨907, 130, 8, 8, 88⟩,
  ⟨907, 136, 8, 8, 86⟩,
  ⟨907, 137, 8, 8, 106⟩,
  ⟨907, 138, 8, 8, 106⟩,
  ⟨907, 256, 8, 8, 54⟩,
  ⟨907, 257, 8, 8, 88⟩,
  ⟨907, 258, 8, 8, 88⟩,
  ⟨907, 264, 8, 8, 86⟩,
  ⟨907, 265, 8, 8, 106⟩,
  ⟨907, 266, 8, 8, 106⟩,
  ⟨907, 384, 6, 10, 86⟩,
  ⟨907, 385, 6, 10, 102⟩,
  ⟨907, 386, 6, 10, 102⟩,
  ⟨907, 392, 6, 10, 102⟩,
  ⟨907, 393, 6, 10, 108⟩,
  ⟨907, 394, 6, 10, 108⟩,
  ⟨907, 512, 8, 8, 54⟩,
  ⟨907, 513, 8, 8, 88⟩,
  ⟨907, 514, 8, 8, 88⟩,
  ⟨907, 520, 8, 8, 86⟩,
  ⟨907, 521, 8, 8, 106⟩,
  ⟨907, 522, 8, 8, 106⟩,
  ⟨907, 640, 6, 10, 86⟩,
  ⟨907, 641, 6, 10, 102⟩,
  ⟨907, 642, 6, 10, 102⟩,
  ⟨907, 648, 6, 10, 102⟩,
  ⟨907, 649, 6, 10, 108⟩,
  ⟨907, 650, 6, 10, 108⟩,
  ⟨907, 768, 6, 10, 86⟩,
  ⟨907, 769, 6, 10, 102⟩,
  ⟨907, 770, 6, 10, 102⟩,
  ⟨907, 776, 6, 10, 102⟩,
  ⟨907, 777, 6, 10, 108⟩,
  ⟨907, 778, 6, 10, 108⟩,
  ⟨907, 896, 4, 12, 94⟩,
  ⟨907, 897, 4, 12, 92⟩,
  ⟨907, 898, 4, 12, 92⟩,
  ⟨907, 904, 4, 12, 100⟩,
  ⟨907, 905, 4, 12, 90⟩,
  ⟨907, 906, 4, 12, 90⟩,
  ⟨908, 4, 8, 8, 46⟩,
  ⟨908, 8, 8, 8, 46⟩,
  ⟨908, 128, 8, 8, 46⟩,
  ⟨908, 132, 8, 10, 72⟩,
  ⟨908, 136, 8, 10, 72⟩,
  ⟨908, 256, 8, 8, 46⟩,
  ⟨908, 260, 8, 10, 72⟩,
  ⟨908, 264, 8, 10, 72⟩,
  ⟨908, 384, 8, 10, 72⟩,
  ⟨908, 388, 8, 10, 86⟩,
  ⟨908, 392, 8, 10, 86⟩,
  ⟨908, 512, 8, 8, 46⟩,
  ⟨908, 516, 8, 10, 72⟩,
  ⟨908, 520, 8, 10, 72⟩,
  ⟨908, 640, 8, 10, 72⟩,
  ⟨908, 644, 8, 10, 86⟩,
  ⟨908, 648, 8, 10, 86⟩,
  ⟨908, 768, 8, 10, 72⟩,
  ⟨908, 772, 8, 10, 86⟩,
  ⟨908, 776, 8, 10, 86⟩,
  ⟨908, 896, 6, 12, 80⟩,
  ⟨908, 900, 6, 12, 76⟩,
  ⟨908, 904, 6, 12, 76⟩]

theorem erdos1011PriceS10A6L5StarRange907Keys : erdos1011PriceS10A6L5StarRange907Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange907Domain 907 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange907Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange907Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange907 {R J : Nat}
    (hR : 907 ≤ R ∧ R < 909) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange907Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange907Keys erdos1011PriceS10A6L5StarRange907Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange907
