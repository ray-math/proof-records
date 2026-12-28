import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range721Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range721Table : List Erdos1011PriceWitness := [
  ⟨721, 1, 8, 6, 38⟩,
  ⟨721, 16, 8, 6, 38⟩,
  ⟨721, 17, 8, 6, 60⟩,
  ⟨721, 64, 8, 6, 40⟩,
  ⟨721, 65, 6, 6, 62⟩,
  ⟨721, 80, 6, 8, 64⟩,
  ⟨721, 81, 6, 8, 72⟩,
  ⟨721, 128, 8, 6, 40⟩,
  ⟨721, 129, 6, 8, 64⟩,
  ⟨721, 144, 6, 6, 62⟩,
  ⟨721, 145, 6, 8, 72⟩,
  ⟨721, 512, 6, 8, 36⟩,
  ⟨721, 513, 6, 8, 56⟩,
  ⟨721, 528, 6, 8, 56⟩,
  ⟨721, 529, 6, 8, 64⟩,
  ⟨721, 576, 6, 8, 54⟩,
  ⟨721, 577, 6, 8, 62⟩,
  ⟨721, 592, 6, 8, 62⟩,
  ⟨721, 593, 6, 8, 58⟩,
  ⟨721, 640, 6, 8, 54⟩,
  ⟨721, 641, 6, 8, 62⟩,
  ⟨721, 656, 6, 8, 62⟩,
  ⟨721, 657, 6, 8, 58⟩,
  ⟨722, 2, 8, 6, 40⟩,
  ⟨722, 16, 8, 6, 38⟩,
  ⟨722, 18, 6, 6, 62⟩,
  ⟨722, 64, 8, 6, 38⟩,
  ⟨722, 66, 6, 6, 64⟩,
  ⟨722, 80, 8, 6, 64⟩,
  ⟨722, 82, 6, 8, 72⟩,
  ⟨722, 128, 8, 8, 40⟩,
  ⟨722, 130, 6, 8, 60⟩,
  ⟨722, 144, 6, 8, 62⟩,
  ⟨722, 146, 6, 8, 68⟩,
  ⟨722, 512, 6, 8, 38⟩,
  ⟨722, 514, 6, 8, 56⟩,
  ⟨722, 528, 6, 8, 58⟩,
  ⟨722, 530, 6, 8, 64⟩,
  ⟨722, 576, 6, 8, 58⟩,
  ⟨722, 578, 6, 8, 64⟩,
  ⟨722, 592, 6, 8, 66⟩,
  ⟨722, 594, 6, 8, 60⟩,
  ⟨722, 640, 6, 8, 54⟩,
  ⟨722, 642, 4, 8, 60⟩,
  ⟨722, 656, 6, 8, 62⟩,
  ⟨722, 658, 4, 8, 56⟩]

theorem erdos1011PriceS10A4L9Range721Keys : erdos1011PriceS10A4L9Range721Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range721Domain 721 2 := by decide +kernel

theorem erdos1011PriceS10A4L9Range721Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range721Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range721 {R J : Nat}
    (hR : 721 ≤ R ∧ R < 723) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range721Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range721Keys erdos1011PriceS10A4L9Range721Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range721
