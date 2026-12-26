import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range851Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range851Table : List Erdos1011PriceWitness := [
  ⟨851, 1, 6, 8, 44⟩,
  ⟨851, 2, 6, 6, 46⟩,
  ⟨851, 16, 6, 4, 46⟩,
  ⟨851, 17, 6, 8, 70⟩,
  ⟨851, 18, 6, 6, 70⟩,
  ⟨851, 64, 6, 4, 44⟩,
  ⟨851, 65, 6, 6, 70⟩,
  ⟨851, 66, 6, 6, 70⟩,
  ⟨851, 80, 6, 4, 70⟩,
  ⟨851, 81, 6, 8, 84⟩,
  ⟨851, 82, 6, 6, 82⟩,
  ⟨851, 256, 6, 6, 46⟩,
  ⟨851, 258, 6, 6, 72⟩,
  ⟨851, 272, 6, 6, 70⟩,
  ⟨851, 274, 6, 6, 84⟩,
  ⟨851, 320, 6, 6, 70⟩,
  ⟨851, 322, 6, 6, 86⟩,
  ⟨851, 336, 6, 6, 84⟩,
  ⟨851, 338, 6, 8, 88⟩,
  ⟨851, 512, 6, 8, 44⟩,
  ⟨851, 513, 4, 8, 64⟩,
  ⟨851, 514, 6, 8, 68⟩,
  ⟨851, 528, 6, 8, 70⟩,
  ⟨851, 529, 4, 8, 74⟩,
  ⟨851, 530, 4, 8, 82⟩,
  ⟨851, 576, 6, 6, 70⟩,
  ⟨851, 577, 4, 8, 76⟩,
  ⟨851, 578, 6, 8, 82⟩,
  ⟨851, 592, 6, 8, 84⟩,
  ⟨851, 593, 4, 8, 78⟩,
  ⟨851, 594, 6, 8, 84⟩,
  ⟨851, 768, 6, 8, 70⟩,
  ⟨851, 770, 4, 8, 80⟩,
  ⟨851, 784, 6, 8, 84⟩,
  ⟨851, 786, 4, 8, 82⟩,
  ⟨851, 832, 6, 8, 84⟩,
  ⟨851, 834, 4, 8, 84⟩,
  ⟨851, 848, 6, 8, 86⟩,
  ⟨852, 4, 8, 6, 40⟩,
  ⟨852, 16, 8, 6, 38⟩,
  ⟨852, 20, 8, 6, 64⟩,
  ⟨852, 64, 8, 6, 38⟩,
  ⟨852, 68, 8, 6, 62⟩,
  ⟨852, 80, 8, 6, 60⟩,
  ⟨852, 84, 8, 6, 72⟩,
  ⟨852, 256, 8, 6, 40⟩,
  ⟨852, 260, 8, 6, 64⟩,
  ⟨852, 272, 8, 6, 62⟩,
  ⟨852, 276, 8, 6, 72⟩,
  ⟨852, 320, 8, 6, 64⟩,
  ⟨852, 324, 8, 6, 72⟩,
  ⟨852, 336, 8, 6, 72⟩,
  ⟨852, 340, 8, 8, 64⟩,
  ⟨852, 512, 6, 8, 36⟩,
  ⟨852, 516, 6, 8, 54⟩,
  ⟨852, 528, 6, 8, 56⟩,
  ⟨852, 532, 4, 8, 62⟩,
  ⟨852, 576, 6, 8, 56⟩,
  ⟨852, 580, 4, 8, 62⟩,
  ⟨852, 592, 6, 8, 64⟩,
  ⟨852, 596, 4, 8, 58⟩,
  ⟨852, 768, 6, 8, 54⟩,
  ⟨852, 772, 4, 8, 56⟩,
  ⟨852, 784, 4, 8, 62⟩,
  ⟨852, 788, 4, 8, 52⟩,
  ⟨852, 832, 4, 8, 62⟩,
  ⟨852, 836, 4, 8, 52⟩,
  ⟨852, 848, 4, 8, 58⟩]

theorem erdos1011PriceS10A4L9Range851Keys : erdos1011PriceS10A4L9Range851Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range851Domain 851 2 := by decide +kernel

theorem erdos1011PriceS10A4L9Range851Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range851Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range851 {R J : Nat}
    (hR : 851 ≤ R ∧ R < 853) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range851Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range851Keys erdos1011PriceS10A4L9Range851Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range851
