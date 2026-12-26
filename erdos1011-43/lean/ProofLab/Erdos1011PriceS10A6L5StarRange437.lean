import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange437Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange437Table : List Erdos1011PriceWitness := [
  ⟨437, 1, 8, 6, 54⟩,
  ⟨437, 4, 8, 4, 52⟩,
  ⟨437, 5, 8, 6, 86⟩,
  ⟨437, 16, 8, 6, 54⟩,
  ⟨437, 20, 8, 6, 86⟩,
  ⟨437, 32, 8, 8, 54⟩,
  ⟨437, 33, 8, 8, 88⟩,
  ⟨437, 36, 8, 8, 86⟩,
  ⟨437, 37, 8, 8, 106⟩,
  ⟨437, 48, 8, 8, 88⟩,
  ⟨437, 52, 8, 8, 106⟩,
  ⟨437, 128, 8, 8, 54⟩,
  ⟨437, 129, 8, 8, 88⟩,
  ⟨437, 132, 8, 8, 86⟩,
  ⟨437, 133, 8, 8, 106⟩,
  ⟨437, 144, 8, 8, 88⟩,
  ⟨437, 148, 8, 8, 106⟩,
  ⟨437, 160, 6, 10, 86⟩,
  ⟨437, 161, 6, 10, 102⟩,
  ⟨437, 164, 6, 10, 102⟩,
  ⟨437, 165, 6, 10, 108⟩,
  ⟨437, 176, 6, 10, 102⟩,
  ⟨437, 180, 6, 10, 108⟩,
  ⟨437, 256, 8, 8, 54⟩,
  ⟨437, 257, 8, 8, 88⟩,
  ⟨437, 260, 8, 8, 86⟩,
  ⟨437, 261, 8, 8, 106⟩,
  ⟨437, 272, 8, 8, 88⟩,
  ⟨437, 276, 8, 8, 106⟩,
  ⟨437, 288, 6, 10, 86⟩,
  ⟨437, 289, 6, 10, 102⟩,
  ⟨437, 292, 6, 10, 102⟩,
  ⟨437, 293, 6, 10, 108⟩,
  ⟨437, 304, 6, 10, 102⟩,
  ⟨437, 308, 6, 10, 108⟩,
  ⟨437, 384, 6, 10, 86⟩,
  ⟨437, 385, 6, 10, 102⟩,
  ⟨437, 388, 6, 10, 102⟩,
  ⟨437, 389, 6, 10, 108⟩,
  ⟨437, 400, 6, 10, 102⟩,
  ⟨437, 404, 6, 10, 108⟩,
  ⟨437, 416, 4, 12, 94⟩,
  ⟨437, 417, 4, 12, 92⟩,
  ⟨437, 420, 4, 12, 100⟩,
  ⟨437, 421, 4, 12, 90⟩,
  ⟨437, 432, 4, 12, 92⟩,
  ⟨437, 436, 4, 12, 90⟩]

theorem erdos1011PriceS10A6L5StarRange437Keys : erdos1011PriceS10A6L5StarRange437Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange437Domain 437 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange437Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange437Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange437 {R J : Nat}
    (hR : 437 ≤ R ∧ R < 438) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange437Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange437Keys erdos1011PriceS10A6L5StarRange437Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange437
