import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange992Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange992Table : List Erdos1011PriceWitness := [
  ⟨992, 32, 6, 6, 30⟩,
  ⟨992, 64, 6, 6, 30⟩,
  ⟨992, 96, 6, 8, 52⟩,
  ⟨992, 128, 6, 6, 30⟩,
  ⟨992, 160, 6, 8, 52⟩,
  ⟨992, 192, 6, 8, 52⟩,
  ⟨992, 224, 6, 10, 66⟩,
  ⟨992, 256, 6, 6, 30⟩,
  ⟨992, 288, 6, 8, 52⟩,
  ⟨992, 320, 6, 8, 52⟩,
  ⟨992, 352, 6, 10, 66⟩,
  ⟨992, 384, 6, 8, 52⟩,
  ⟨992, 416, 6, 10, 66⟩,
  ⟨992, 448, 6, 10, 66⟩,
  ⟨992, 480, 6, 12, 72⟩,
  ⟨992, 512, 6, 6, 30⟩,
  ⟨992, 544, 6, 8, 52⟩,
  ⟨992, 576, 6, 8, 52⟩,
  ⟨992, 608, 6, 10, 66⟩,
  ⟨992, 640, 6, 8, 52⟩,
  ⟨992, 672, 6, 10, 66⟩,
  ⟨992, 704, 6, 10, 66⟩,
  ⟨992, 736, 6, 12, 72⟩,
  ⟨992, 768, 6, 8, 52⟩,
  ⟨992, 800, 6, 10, 66⟩,
  ⟨992, 832, 6, 10, 66⟩,
  ⟨992, 864, 6, 12, 72⟩,
  ⟨992, 896, 6, 10, 66⟩,
  ⟨992, 928, 6, 12, 72⟩,
  ⟨992, 960, 6, 12, 72⟩,
  ⟨992, 992, 0, 12, 60⟩]

theorem erdos1011PriceS10A6L5StarRange992Keys : erdos1011PriceS10A6L5StarRange992Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange992Domain 992 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange992Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange992Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange992 {R J : Nat}
    (hR : 992 ≤ R ∧ R < 993) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange992Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange992Keys erdos1011PriceS10A6L5StarRange992Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange992
