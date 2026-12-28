import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range1016Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range1016Table : List Erdos1011PriceWitness := [
  ⟨1016, 8, 4, 4, 38⟩,
  ⟨1016, 16, 4, 4, 38⟩,
  ⟨1016, 32, 4, 4, 38⟩,
  ⟨1016, 40, 4, 6, 60⟩,
  ⟨1016, 64, 4, 4, 38⟩,
  ⟨1016, 72, 4, 6, 60⟩,
  ⟨1016, 80, 4, 6, 60⟩,
  ⟨1016, 128, 4, 4, 38⟩,
  ⟨1016, 136, 4, 6, 60⟩,
  ⟨1016, 144, 4, 6, 60⟩,
  ⟨1016, 160, 4, 6, 60⟩,
  ⟨1016, 168, 4, 6, 78⟩,
  ⟨1016, 256, 4, 4, 38⟩,
  ⟨1016, 264, 4, 4, 60⟩,
  ⟨1016, 272, 4, 6, 60⟩,
  ⟨1016, 288, 4, 6, 60⟩,
  ⟨1016, 296, 4, 6, 76⟩,
  ⟨1016, 320, 4, 6, 60⟩,
  ⟨1016, 328, 4, 6, 76⟩,
  ⟨1016, 336, 4, 6, 78⟩,
  ⟨1016, 512, 4, 4, 38⟩,
  ⟨1016, 520, 4, 6, 60⟩,
  ⟨1016, 528, 4, 6, 60⟩,
  ⟨1016, 544, 4, 6, 60⟩,
  ⟨1016, 552, 4, 6, 78⟩,
  ⟨1016, 576, 4, 6, 60⟩,
  ⟨1016, 584, 4, 6, 78⟩,
  ⟨1016, 592, 4, 8, 78⟩,
  ⟨1016, 640, 4, 6, 60⟩,
  ⟨1016, 648, 4, 6, 78⟩,
  ⟨1016, 656, 3, 8, 78⟩,
  ⟨1016, 672, 4, 8, 78⟩,
  ⟨1016, 680, 3, 8, 90⟩,
  ⟨1016, 768, 4, 6, 60⟩,
  ⟨1016, 776, 4, 6, 76⟩,
  ⟨1016, 784, 4, 6, 78⟩,
  ⟨1016, 800, 4, 6, 78⟩,
  ⟨1016, 808, 4, 8, 88⟩,
  ⟨1016, 832, 4, 6, 78⟩,
  ⟨1016, 840, 4, 8, 88⟩,
  ⟨1016, 848, 3, 8, 90⟩]

theorem erdos1011PriceS10A5L9Range1016Keys : erdos1011PriceS10A5L9Range1016Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range1016Domain 1016 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range1016Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range1016Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range1016 {R J : Nat}
    (hR : 1016 ≤ R ∧ R < 1017) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range1016Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range1016Keys erdos1011PriceS10A5L9Range1016Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range1016
