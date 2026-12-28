import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range721Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range721Table : List Erdos1011PriceWitness := [
  ⟨721, 1, 8, 8, 40⟩,
  ⟨721, 16, 8, 8, 40⟩,
  ⟨721, 64, 8, 8, 40⟩,
  ⟨721, 65, 8, 8, 64⟩,
  ⟨721, 80, 8, 8, 64⟩,
  ⟨721, 128, 8, 8, 40⟩,
  ⟨721, 129, 8, 8, 64⟩,
  ⟨721, 144, 8, 8, 64⟩,
  ⟨721, 192, 8, 8, 64⟩,
  ⟨721, 193, 8, 8, 72⟩,
  ⟨721, 208, 8, 8, 72⟩,
  ⟨721, 512, 8, 8, 40⟩,
  ⟨721, 513, 8, 8, 64⟩,
  ⟨721, 528, 8, 8, 64⟩,
  ⟨721, 576, 8, 8, 64⟩,
  ⟨721, 577, 8, 8, 72⟩,
  ⟨721, 592, 8, 8, 72⟩,
  ⟨721, 640, 8, 8, 64⟩,
  ⟨721, 641, 8, 8, 72⟩,
  ⟨721, 656, 8, 8, 72⟩,
  ⟨721, 704, 6, 8, 68⟩,
  ⟨721, 705, 6, 8, 60⟩,
  ⟨721, 720, 6, 8, 60⟩,
  ⟨722, 2, 8, 6, 40⟩,
  ⟨722, 16, 8, 6, 40⟩,
  ⟨722, 18, 8, 8, 64⟩,
  ⟨722, 64, 8, 8, 40⟩,
  ⟨722, 66, 8, 8, 64⟩,
  ⟨722, 80, 8, 8, 64⟩,
  ⟨722, 82, 8, 8, 72⟩,
  ⟨722, 128, 8, 8, 40⟩,
  ⟨722, 130, 8, 8, 64⟩,
  ⟨722, 144, 8, 8, 64⟩,
  ⟨722, 146, 8, 8, 72⟩,
  ⟨722, 192, 8, 8, 64⟩,
  ⟨722, 194, 8, 8, 72⟩,
  ⟨722, 208, 8, 8, 72⟩,
  ⟨722, 210, 8, 8, 64⟩,
  ⟨722, 512, 8, 8, 40⟩,
  ⟨722, 514, 8, 8, 64⟩,
  ⟨722, 528, 8, 8, 64⟩,
  ⟨722, 530, 8, 8, 72⟩,
  ⟨722, 576, 8, 8, 64⟩,
  ⟨722, 578, 8, 8, 72⟩,
  ⟨722, 592, 8, 8, 72⟩,
  ⟨722, 594, 8, 8, 64⟩,
  ⟨722, 640, 8, 8, 64⟩,
  ⟨722, 642, 8, 8, 72⟩,
  ⟨722, 656, 8, 8, 72⟩,
  ⟨722, 658, 8, 8, 64⟩,
  ⟨722, 704, 6, 8, 64⟩,
  ⟨722, 706, 4, 8, 58⟩,
  ⟨722, 720, 4, 8, 58⟩]

theorem erdos1011PriceS10A4L5Range721Keys : erdos1011PriceS10A4L5Range721Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range721Domain 721 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range721Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range721Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range721 {R J : Nat}
    (hR : 721 ≤ R ∧ R < 723) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range721Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range721Keys erdos1011PriceS10A4L5Range721Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range721
