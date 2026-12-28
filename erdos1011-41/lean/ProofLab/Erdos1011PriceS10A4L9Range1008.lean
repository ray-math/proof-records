import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range1008Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range1008Table : List Erdos1011PriceWitness := [
  ⟨1008, 16, 6, 4, 36⟩,
  ⟨1008, 32, 6, 6, 36⟩,
  ⟨1008, 64, 6, 6, 36⟩,
  ⟨1008, 80, 6, 6, 62⟩,
  ⟨1008, 128, 6, 6, 36⟩,
  ⟨1008, 144, 6, 6, 62⟩,
  ⟨1008, 160, 4, 8, 64⟩,
  ⟨1008, 256, 6, 4, 36⟩,
  ⟨1008, 272, 6, 6, 60⟩,
  ⟨1008, 288, 6, 6, 62⟩,
  ⟨1008, 320, 6, 6, 62⟩,
  ⟨1008, 336, 4, 8, 78⟩,
  ⟨1008, 512, 6, 6, 36⟩,
  ⟨1008, 528, 6, 6, 62⟩,
  ⟨1008, 544, 4, 8, 64⟩,
  ⟨1008, 576, 4, 8, 64⟩,
  ⟨1008, 592, 4, 8, 74⟩,
  ⟨1008, 640, 4, 8, 64⟩,
  ⟨1008, 656, 4, 8, 74⟩,
  ⟨1008, 672, 4, 8, 70⟩,
  ⟨1008, 768, 6, 6, 62⟩,
  ⟨1008, 784, 4, 8, 78⟩,
  ⟨1008, 800, 4, 8, 74⟩,
  ⟨1008, 832, 4, 8, 74⟩,
  ⟨1008, 848, 4, 8, 76⟩,
  ⟨1009, 1, 4, 4, 38⟩,
  ⟨1009, 16, 4, 4, 38⟩,
  ⟨1009, 17, 4, 4, 60⟩,
  ⟨1009, 32, 4, 4, 38⟩,
  ⟨1009, 33, 4, 6, 60⟩,
  ⟨1009, 64, 4, 4, 38⟩,
  ⟨1009, 65, 4, 6, 60⟩,
  ⟨1009, 80, 4, 6, 60⟩,
  ⟨1009, 81, 4, 6, 76⟩,
  ⟨1009, 128, 4, 4, 38⟩,
  ⟨1009, 129, 4, 6, 60⟩,
  ⟨1009, 144, 4, 6, 60⟩,
  ⟨1009, 145, 4, 6, 76⟩,
  ⟨1009, 160, 4, 6, 60⟩,
  ⟨1009, 161, 4, 6, 78⟩,
  ⟨1009, 256, 4, 4, 38⟩,
  ⟨1009, 272, 4, 6, 60⟩,
  ⟨1009, 288, 4, 6, 60⟩,
  ⟨1009, 320, 4, 6, 60⟩,
  ⟨1009, 336, 4, 6, 78⟩,
  ⟨1009, 512, 4, 4, 38⟩,
  ⟨1009, 513, 4, 6, 60⟩,
  ⟨1009, 528, 4, 6, 60⟩,
  ⟨1009, 529, 4, 6, 76⟩,
  ⟨1009, 544, 4, 6, 60⟩,
  ⟨1009, 545, 4, 6, 78⟩,
  ⟨1009, 576, 4, 6, 60⟩,
  ⟨1009, 577, 4, 6, 78⟩,
  ⟨1009, 592, 4, 6, 78⟩,
  ⟨1009, 593, 4, 8, 86⟩,
  ⟨1009, 640, 4, 6, 60⟩,
  ⟨1009, 641, 4, 6, 78⟩,
  ⟨1009, 656, 4, 6, 78⟩,
  ⟨1009, 657, 4, 8, 86⟩,
  ⟨1009, 672, 4, 8, 76⟩,
  ⟨1009, 673, 3, 8, 84⟩,
  ⟨1009, 768, 4, 6, 60⟩,
  ⟨1009, 784, 4, 6, 78⟩,
  ⟨1009, 800, 3, 8, 76⟩,
  ⟨1009, 832, 4, 8, 76⟩,
  ⟨1009, 848, 3, 8, 84⟩]

theorem erdos1011PriceS10A4L9Range1008Keys : erdos1011PriceS10A4L9Range1008Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range1008Domain 1008 2 := by decide +kernel

theorem erdos1011PriceS10A4L9Range1008Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range1008Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range1008 {R J : Nat}
    (hR : 1008 ≤ R ∧ R < 1010) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range1008Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range1008Keys erdos1011PriceS10A4L9Range1008Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range1008
