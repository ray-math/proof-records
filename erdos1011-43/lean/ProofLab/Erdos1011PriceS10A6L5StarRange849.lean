import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange849Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange849Table : List Erdos1011PriceWitness := [
  ⟨849, 1, 8, 8, 46⟩,
  ⟨849, 16, 8, 8, 46⟩,
  ⟨849, 64, 8, 8, 46⟩,
  ⟨849, 65, 8, 10, 72⟩,
  ⟨849, 80, 8, 10, 72⟩,
  ⟨849, 256, 8, 8, 46⟩,
  ⟨849, 257, 8, 10, 72⟩,
  ⟨849, 272, 8, 10, 72⟩,
  ⟨849, 320, 8, 10, 72⟩,
  ⟨849, 321, 8, 10, 86⟩,
  ⟨849, 336, 8, 10, 86⟩,
  ⟨849, 512, 8, 8, 46⟩,
  ⟨849, 513, 8, 10, 72⟩,
  ⟨849, 528, 8, 10, 72⟩,
  ⟨849, 576, 8, 10, 72⟩,
  ⟨849, 577, 8, 10, 86⟩,
  ⟨849, 592, 8, 10, 86⟩,
  ⟨849, 768, 8, 10, 72⟩,
  ⟨849, 769, 8, 10, 86⟩,
  ⟨849, 784, 8, 10, 86⟩,
  ⟨849, 832, 6, 12, 80⟩,
  ⟨849, 833, 6, 12, 76⟩,
  ⟨849, 848, 6, 12, 76⟩,
  ⟨850, 2, 10, 6, 48⟩,
  ⟨850, 16, 10, 6, 48⟩,
  ⟨850, 18, 8, 8, 76⟩,
  ⟨850, 64, 8, 10, 50⟩,
  ⟨850, 66, 8, 10, 76⟩,
  ⟨850, 80, 8, 10, 76⟩,
  ⟨850, 82, 8, 10, 86⟩,
  ⟨850, 256, 8, 10, 50⟩,
  ⟨850, 258, 8, 10, 76⟩,
  ⟨850, 272, 8, 10, 76⟩,
  ⟨850, 274, 8, 10, 86⟩,
  ⟨850, 320, 8, 10, 76⟩,
  ⟨850, 322, 8, 10, 88⟩,
  ⟨850, 336, 8, 10, 88⟩,
  ⟨850, 338, 8, 12, 84⟩,
  ⟨850, 512, 8, 10, 50⟩,
  ⟨850, 514, 8, 10, 76⟩,
  ⟨850, 528, 8, 10, 76⟩,
  ⟨850, 530, 8, 10, 86⟩,
  ⟨850, 576, 8, 10, 76⟩,
  ⟨850, 578, 8, 10, 88⟩,
  ⟨850, 592, 8, 10, 88⟩,
  ⟨850, 594, 8, 12, 84⟩,
  ⟨850, 768, 8, 10, 76⟩,
  ⟨850, 770, 8, 10, 88⟩,
  ⟨850, 784, 8, 10, 88⟩,
  ⟨850, 786, 8, 12, 84⟩,
  ⟨850, 832, 6, 12, 76⟩,
  ⟨850, 834, 4, 12, 74⟩,
  ⟨850, 848, 4, 12, 74⟩,
  ⟨850, 850, 0, 12, 60⟩]

theorem erdos1011PriceS10A6L5StarRange849Keys : erdos1011PriceS10A6L5StarRange849Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange849Domain 849 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange849Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange849Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange849 {R J : Nat}
    (hR : 849 ≤ R ∧ R < 851) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange849Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange849Keys erdos1011PriceS10A6L5StarRange849Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange849
