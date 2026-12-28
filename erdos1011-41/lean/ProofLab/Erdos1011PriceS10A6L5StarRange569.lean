import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange569Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange569Table : List Erdos1011PriceWitness := [
  ⟨569, 1, 10, 8, 50⟩,
  ⟨569, 8, 10, 8, 50⟩,
  ⟨569, 9, 8, 10, 80⟩,
  ⟨569, 16, 10, 10, 50⟩,
  ⟨569, 32, 10, 10, 50⟩,
  ⟨569, 33, 8, 10, 80⟩,
  ⟨569, 40, 8, 10, 80⟩,
  ⟨569, 41, 8, 10, 92⟩,
  ⟨569, 48, 8, 10, 80⟩,
  ⟨569, 512, 10, 10, 50⟩,
  ⟨569, 513, 8, 10, 80⟩,
  ⟨569, 520, 8, 10, 80⟩,
  ⟨569, 521, 8, 10, 92⟩,
  ⟨569, 528, 8, 10, 80⟩,
  ⟨569, 544, 8, 10, 80⟩,
  ⟨569, 545, 8, 12, 90⟩,
  ⟨569, 552, 8, 12, 90⟩,
  ⟨569, 553, 8, 12, 84⟩,
  ⟨569, 560, 8, 12, 88⟩,
  ⟨570, 2, 10, 6, 52⟩,
  ⟨570, 8, 10, 8, 54⟩,
  ⟨570, 10, 10, 8, 84⟩,
  ⟨570, 16, 10, 8, 54⟩,
  ⟨570, 18, 10, 8, 84⟩,
  ⟨570, 32, 10, 10, 54⟩,
  ⟨570, 34, 10, 10, 84⟩,
  ⟨570, 40, 10, 10, 86⟩,
  ⟨570, 42, 10, 10, 98⟩,
  ⟨570, 48, 10, 10, 86⟩,
  ⟨570, 50, 10, 10, 98⟩,
  ⟨570, 512, 10, 10, 54⟩,
  ⟨570, 514, 10, 10, 84⟩,
  ⟨570, 520, 10, 10, 86⟩,
  ⟨570, 522, 10, 10, 98⟩,
  ⟨570, 528, 10, 10, 86⟩,
  ⟨570, 530, 10, 10, 98⟩,
  ⟨570, 544, 8, 12, 76⟩,
  ⟨570, 546, 8, 12, 88⟩,
  ⟨570, 552, 6, 12, 86⟩,
  ⟨570, 554, 8, 12, 82⟩,
  ⟨570, 560, 6, 12, 86⟩,
  ⟨570, 562, 8, 12, 82⟩,
  ⟨571, 1, 8, 8, 56⟩,
  ⟨571, 2, 8, 6, 56⟩,
  ⟨571, 8, 8, 6, 56⟩,
  ⟨571, 9, 8, 8, 90⟩,
  ⟨571, 10, 8, 8, 90⟩,
  ⟨571, 16, 8, 8, 56⟩,
  ⟨571, 18, 8, 8, 90⟩,
  ⟨571, 32, 8, 8, 56⟩,
  ⟨571, 33, 8, 10, 90⟩,
  ⟨571, 34, 8, 8, 90⟩,
  ⟨571, 40, 8, 8, 90⟩,
  ⟨571, 41, 8, 10, 110⟩,
  ⟨571, 42, 8, 10, 110⟩,
  ⟨571, 48, 8, 10, 90⟩,
  ⟨571, 50, 8, 10, 110⟩,
  ⟨571, 512, 8, 8, 56⟩,
  ⟨571, 513, 8, 10, 90⟩,
  ⟨571, 514, 8, 8, 90⟩,
  ⟨571, 520, 8, 8, 90⟩,
  ⟨571, 521, 8, 10, 110⟩,
  ⟨571, 522, 8, 10, 110⟩,
  ⟨571, 528, 8, 10, 90⟩,
  ⟨571, 530, 8, 10, 110⟩,
  ⟨571, 544, 8, 10, 90⟩,
  ⟨571, 545, 6, 12, 106⟩,
  ⟨571, 546, 8, 10, 110⟩,
  ⟨571, 552, 8, 10, 110⟩,
  ⟨571, 553, 6, 12, 110⟩,
  ⟨571, 554, 8, 12, 116⟩,
  ⟨571, 560, 6, 12, 106⟩,
  ⟨571, 562, 6, 12, 110⟩]

theorem erdos1011PriceS10A6L5StarRange569Keys : erdos1011PriceS10A6L5StarRange569Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange569Domain 569 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange569Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange569Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange569 {R J : Nat}
    (hR : 569 ≤ R ∧ R < 572) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange569Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange569Keys erdos1011PriceS10A6L5StarRange569Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange569
