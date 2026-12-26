import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange313Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange313Table : List Erdos1011PriceWitness := [
  ⟨313, 1, 10, 8, 50⟩,
  ⟨313, 8, 10, 8, 50⟩,
  ⟨313, 9, 8, 10, 80⟩,
  ⟨313, 16, 10, 10, 50⟩,
  ⟨313, 32, 10, 10, 50⟩,
  ⟨313, 33, 8, 10, 80⟩,
  ⟨313, 40, 8, 10, 80⟩,
  ⟨313, 41, 8, 10, 92⟩,
  ⟨313, 48, 8, 10, 80⟩,
  ⟨313, 256, 10, 10, 50⟩,
  ⟨313, 257, 8, 10, 80⟩,
  ⟨313, 264, 8, 10, 80⟩,
  ⟨313, 265, 8, 10, 92⟩,
  ⟨313, 272, 8, 10, 80⟩,
  ⟨313, 288, 8, 10, 80⟩,
  ⟨313, 289, 8, 12, 90⟩,
  ⟨313, 296, 8, 12, 90⟩,
  ⟨313, 297, 8, 12, 84⟩,
  ⟨313, 304, 8, 12, 88⟩,
  ⟨314, 2, 10, 6, 52⟩,
  ⟨314, 8, 10, 8, 54⟩,
  ⟨314, 10, 10, 8, 84⟩,
  ⟨314, 16, 10, 8, 54⟩,
  ⟨314, 18, 10, 8, 84⟩,
  ⟨314, 32, 10, 10, 54⟩,
  ⟨314, 34, 10, 10, 84⟩,
  ⟨314, 40, 10, 10, 86⟩,
  ⟨314, 42, 10, 10, 98⟩,
  ⟨314, 48, 10, 10, 86⟩,
  ⟨314, 50, 10, 10, 98⟩,
  ⟨314, 256, 10, 10, 54⟩,
  ⟨314, 258, 10, 10, 84⟩,
  ⟨314, 264, 10, 10, 86⟩,
  ⟨314, 266, 10, 10, 98⟩,
  ⟨314, 272, 10, 10, 86⟩,
  ⟨314, 274, 10, 10, 98⟩,
  ⟨314, 288, 8, 12, 76⟩,
  ⟨314, 290, 8, 12, 88⟩,
  ⟨314, 296, 6, 12, 86⟩,
  ⟨314, 298, 8, 12, 82⟩,
  ⟨314, 304, 6, 12, 86⟩,
  ⟨314, 306, 8, 12, 82⟩,
  ⟨315, 1, 8, 8, 56⟩,
  ⟨315, 2, 8, 6, 56⟩,
  ⟨315, 8, 8, 6, 56⟩,
  ⟨315, 9, 8, 8, 90⟩,
  ⟨315, 10, 8, 8, 90⟩,
  ⟨315, 16, 8, 8, 56⟩,
  ⟨315, 18, 8, 8, 90⟩,
  ⟨315, 32, 8, 8, 56⟩,
  ⟨315, 33, 8, 10, 90⟩,
  ⟨315, 34, 8, 8, 90⟩,
  ⟨315, 40, 8, 8, 90⟩,
  ⟨315, 41, 8, 10, 110⟩,
  ⟨315, 42, 8, 10, 110⟩,
  ⟨315, 48, 8, 10, 90⟩,
  ⟨315, 50, 8, 10, 110⟩,
  ⟨315, 256, 8, 8, 56⟩,
  ⟨315, 257, 8, 10, 90⟩,
  ⟨315, 258, 8, 8, 90⟩,
  ⟨315, 264, 8, 8, 90⟩,
  ⟨315, 265, 8, 10, 110⟩,
  ⟨315, 266, 8, 10, 110⟩,
  ⟨315, 272, 8, 10, 90⟩,
  ⟨315, 274, 8, 10, 110⟩,
  ⟨315, 288, 8, 10, 90⟩,
  ⟨315, 289, 6, 12, 106⟩,
  ⟨315, 290, 8, 10, 110⟩,
  ⟨315, 296, 8, 10, 110⟩,
  ⟨315, 297, 6, 12, 110⟩,
  ⟨315, 298, 8, 12, 116⟩,
  ⟨315, 304, 6, 12, 106⟩,
  ⟨315, 306, 6, 12, 110⟩]

theorem erdos1011PriceS10A6L5StarRange313Keys : erdos1011PriceS10A6L5StarRange313Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange313Domain 313 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange313Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange313Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange313 {R J : Nat}
    (hR : 313 ≤ R ∧ R < 316) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange313Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange313Keys erdos1011PriceS10A6L5StarRange313Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange313
