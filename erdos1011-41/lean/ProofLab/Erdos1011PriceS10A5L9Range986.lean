import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range986Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range986Table : List Erdos1011PriceWitness := [
  ⟨986, 2, 6, 2, 44⟩,
  ⟨986, 8, 6, 4, 46⟩,
  ⟨986, 10, 6, 4, 76⟩,
  ⟨986, 16, 6, 4, 46⟩,
  ⟨986, 18, 6, 4, 74⟩,
  ⟨986, 64, 6, 4, 46⟩,
  ⟨986, 66, 6, 4, 74⟩,
  ⟨986, 72, 5, 6, 76⟩,
  ⟨986, 74, 4, 6, 92⟩,
  ⟨986, 80, 5, 6, 78⟩,
  ⟨986, 82, 4, 6, 94⟩,
  ⟨986, 128, 6, 6, 46⟩,
  ⟨986, 130, 4, 6, 72⟩,
  ⟨986, 136, 4, 6, 72⟩,
  ⟨986, 138, 4, 6, 88⟩,
  ⟨986, 144, 4, 6, 72⟩,
  ⟨986, 146, 4, 6, 86⟩,
  ⟨986, 256, 6, 4, 46⟩,
  ⟨986, 258, 6, 4, 76⟩,
  ⟨986, 264, 5, 6, 76⟩,
  ⟨986, 266, 4, 6, 94⟩,
  ⟨986, 272, 5, 6, 76⟩,
  ⟨986, 274, 4, 6, 92⟩,
  ⟨986, 320, 5, 6, 76⟩,
  ⟨986, 322, 4, 6, 92⟩,
  ⟨986, 328, 4, 6, 90⟩,
  ⟨986, 330, 4, 6, 100⟩,
  ⟨986, 336, 4, 6, 94⟩,
  ⟨986, 338, 4, 6, 102⟩,
  ⟨986, 512, 6, 6, 46⟩,
  ⟨986, 514, 4, 6, 72⟩,
  ⟨986, 520, 4, 6, 72⟩,
  ⟨986, 522, 4, 6, 88⟩,
  ⟨986, 528, 4, 6, 72⟩,
  ⟨986, 530, 4, 6, 86⟩,
  ⟨986, 576, 4, 6, 72⟩,
  ⟨986, 578, 4, 6, 86⟩,
  ⟨986, 584, 4, 8, 86⟩,
  ⟨986, 586, 4, 8, 94⟩,
  ⟨986, 592, 4, 8, 88⟩,
  ⟨986, 594, 4, 8, 96⟩,
  ⟨986, 640, 4, 8, 66⟩,
  ⟨986, 642, 4, 8, 82⟩,
  ⟨986, 648, 3, 8, 82⟩,
  ⟨986, 650, 3, 8, 91⟩,
  ⟨986, 656, 3, 8, 80⟩,
  ⟨986, 658, 3, 8, 87⟩,
  ⟨986, 768, 4, 6, 72⟩,
  ⟨986, 770, 4, 6, 88⟩,
  ⟨986, 776, 4, 8, 86⟩,
  ⟨986, 778, 4, 8, 96⟩,
  ⟨986, 784, 4, 8, 86⟩,
  ⟨986, 786, 4, 8, 94⟩,
  ⟨986, 832, 4, 8, 86⟩,
  ⟨986, 834, 4, 8, 94⟩,
  ⟨986, 840, 4, 8, 92⟩,
  ⟨986, 842, 4, 8, 96⟩,
  ⟨986, 848, 4, 8, 96⟩,
  ⟨986, 850, 4, 8, 98⟩]

theorem erdos1011PriceS10A5L9Range986Keys : erdos1011PriceS10A5L9Range986Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range986Domain 986 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range986Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range986Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range986 {R J : Nat}
    (hR : 986 ≤ R ∧ R < 987) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range986Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range986Keys erdos1011PriceS10A5L9Range986Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range986
