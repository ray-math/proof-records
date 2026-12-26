import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange241Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange241Table : List Erdos1011PriceWitness := [
  ⟨241, 1, 8, 8, 46⟩,
  ⟨241, 16, 8, 8, 46⟩,
  ⟨241, 32, 8, 8, 46⟩,
  ⟨241, 33, 8, 10, 72⟩,
  ⟨241, 48, 8, 10, 72⟩,
  ⟨241, 64, 8, 8, 46⟩,
  ⟨241, 65, 8, 10, 72⟩,
  ⟨241, 80, 8, 10, 72⟩,
  ⟨241, 96, 8, 10, 72⟩,
  ⟨241, 97, 8, 10, 86⟩,
  ⟨241, 112, 8, 10, 86⟩,
  ⟨241, 128, 8, 8, 46⟩,
  ⟨241, 129, 8, 10, 72⟩,
  ⟨241, 144, 8, 10, 72⟩,
  ⟨241, 160, 8, 10, 72⟩,
  ⟨241, 161, 8, 10, 86⟩,
  ⟨241, 176, 8, 10, 86⟩,
  ⟨241, 192, 8, 10, 72⟩,
  ⟨241, 193, 8, 10, 86⟩,
  ⟨241, 208, 8, 10, 86⟩,
  ⟨241, 224, 6, 12, 80⟩,
  ⟨241, 225, 6, 12, 76⟩,
  ⟨241, 240, 6, 12, 76⟩,
  ⟨242, 2, 10, 6, 48⟩,
  ⟨242, 16, 10, 6, 48⟩,
  ⟨242, 18, 8, 8, 76⟩,
  ⟨242, 32, 8, 10, 50⟩,
  ⟨242, 34, 8, 10, 76⟩,
  ⟨242, 48, 8, 10, 76⟩,
  ⟨242, 50, 8, 10, 86⟩,
  ⟨242, 64, 8, 10, 50⟩,
  ⟨242, 66, 8, 10, 76⟩,
  ⟨242, 80, 8, 10, 76⟩,
  ⟨242, 82, 8, 10, 86⟩,
  ⟨242, 96, 8, 10, 76⟩,
  ⟨242, 98, 8, 10, 88⟩,
  ⟨242, 112, 8, 10, 88⟩,
  ⟨242, 114, 8, 12, 84⟩,
  ⟨242, 128, 8, 10, 50⟩,
  ⟨242, 130, 8, 10, 76⟩,
  ⟨242, 144, 8, 10, 76⟩,
  ⟨242, 146, 8, 10, 86⟩,
  ⟨242, 160, 8, 10, 76⟩,
  ⟨242, 162, 8, 10, 88⟩,
  ⟨242, 176, 8, 10, 88⟩,
  ⟨242, 178, 8, 12, 84⟩,
  ⟨242, 192, 8, 10, 76⟩,
  ⟨242, 194, 8, 10, 88⟩,
  ⟨242, 208, 8, 10, 88⟩,
  ⟨242, 210, 8, 12, 84⟩,
  ⟨242, 224, 6, 12, 76⟩,
  ⟨242, 226, 4, 12, 74⟩,
  ⟨242, 240, 4, 12, 74⟩,
  ⟨242, 242, 0, 12, 60⟩]

theorem erdos1011PriceS10A6L5StarRange241Keys : erdos1011PriceS10A6L5StarRange241Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange241Domain 241 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange241Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange241Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange241 {R J : Nat}
    (hR : 241 ≤ R ∧ R < 243) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange241Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange241Keys erdos1011PriceS10A6L5StarRange241Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange241
