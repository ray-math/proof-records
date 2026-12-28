import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange438Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange438Table : List Erdos1011PriceWitness := [
  ⟨438, 2, 8, 6, 54⟩,
  ⟨438, 4, 8, 6, 54⟩,
  ⟨438, 16, 8, 4, 52⟩,
  ⟨438, 18, 8, 6, 86⟩,
  ⟨438, 20, 8, 6, 86⟩,
  ⟨438, 32, 8, 8, 54⟩,
  ⟨438, 34, 8, 8, 88⟩,
  ⟨438, 36, 8, 8, 88⟩,
  ⟨438, 48, 8, 8, 86⟩,
  ⟨438, 50, 8, 8, 106⟩,
  ⟨438, 52, 8, 8, 106⟩,
  ⟨438, 128, 8, 8, 54⟩,
  ⟨438, 130, 8, 8, 88⟩,
  ⟨438, 132, 8, 8, 88⟩,
  ⟨438, 144, 8, 8, 86⟩,
  ⟨438, 146, 8, 8, 106⟩,
  ⟨438, 148, 8, 8, 106⟩,
  ⟨438, 160, 6, 10, 86⟩,
  ⟨438, 162, 6, 10, 102⟩,
  ⟨438, 164, 6, 10, 102⟩,
  ⟨438, 176, 6, 10, 102⟩,
  ⟨438, 178, 6, 10, 108⟩,
  ⟨438, 180, 6, 10, 108⟩,
  ⟨438, 256, 8, 8, 54⟩,
  ⟨438, 258, 8, 8, 88⟩,
  ⟨438, 260, 8, 8, 88⟩,
  ⟨438, 272, 8, 8, 86⟩,
  ⟨438, 274, 8, 8, 106⟩,
  ⟨438, 276, 8, 8, 106⟩,
  ⟨438, 288, 6, 10, 86⟩,
  ⟨438, 290, 6, 10, 102⟩,
  ⟨438, 292, 6, 10, 102⟩,
  ⟨438, 304, 6, 10, 102⟩,
  ⟨438, 306, 6, 10, 108⟩,
  ⟨438, 308, 6, 10, 108⟩,
  ⟨438, 384, 6, 10, 86⟩,
  ⟨438, 386, 6, 10, 102⟩,
  ⟨438, 388, 6, 10, 102⟩,
  ⟨438, 400, 6, 10, 102⟩,
  ⟨438, 402, 6, 10, 108⟩,
  ⟨438, 404, 6, 10, 108⟩,
  ⟨438, 416, 4, 12, 94⟩,
  ⟨438, 418, 4, 12, 92⟩,
  ⟨438, 420, 4, 12, 92⟩,
  ⟨438, 432, 4, 12, 100⟩,
  ⟨438, 434, 4, 12, 90⟩,
  ⟨438, 436, 4, 12, 90⟩]

theorem erdos1011PriceS10A6L5StarRange438Keys : erdos1011PriceS10A6L5StarRange438Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange438Domain 438 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange438Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange438Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange438 {R J : Nat}
    (hR : 438 ≤ R ∧ R < 439) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange438Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange438Keys erdos1011PriceS10A6L5StarRange438Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange438
