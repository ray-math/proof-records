import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range978Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range978Table : List Erdos1011PriceWitness := [
  ⟨978, 2, 8, 4, 46⟩,
  ⟨978, 16, 8, 4, 46⟩,
  ⟨978, 18, 6, 6, 76⟩,
  ⟨978, 64, 8, 8, 48⟩,
  ⟨978, 66, 6, 8, 76⟩,
  ⟨978, 80, 6, 8, 76⟩,
  ⟨978, 82, 6, 8, 90⟩,
  ⟨978, 128, 8, 8, 48⟩,
  ⟨978, 130, 6, 8, 76⟩,
  ⟨978, 144, 6, 8, 76⟩,
  ⟨978, 146, 6, 8, 90⟩,
  ⟨978, 192, 6, 8, 72⟩,
  ⟨978, 194, 6, 8, 86⟩,
  ⟨978, 208, 6, 8, 86⟩,
  ⟨978, 210, 6, 8, 88⟩,
  ⟨978, 256, 8, 8, 48⟩,
  ⟨978, 258, 6, 8, 76⟩,
  ⟨978, 272, 6, 8, 76⟩,
  ⟨978, 274, 6, 8, 90⟩,
  ⟨978, 320, 6, 8, 72⟩,
  ⟨978, 322, 6, 8, 86⟩,
  ⟨978, 336, 6, 8, 86⟩,
  ⟨978, 338, 6, 8, 88⟩,
  ⟨978, 384, 6, 8, 72⟩,
  ⟨978, 386, 6, 8, 86⟩,
  ⟨978, 400, 6, 8, 86⟩,
  ⟨978, 402, 6, 8, 88⟩,
  ⟨978, 448, 4, 8, 82⟩,
  ⟨978, 450, 4, 8, 84⟩,
  ⟨978, 464, 4, 8, 84⟩,
  ⟨978, 512, 8, 8, 48⟩,
  ⟨978, 514, 6, 8, 76⟩,
  ⟨978, 528, 6, 8, 76⟩,
  ⟨978, 530, 6, 8, 90⟩,
  ⟨978, 576, 6, 8, 72⟩,
  ⟨978, 578, 6, 8, 86⟩,
  ⟨978, 592, 6, 8, 86⟩,
  ⟨978, 594, 6, 8, 88⟩,
  ⟨978, 640, 6, 8, 72⟩,
  ⟨978, 642, 6, 8, 86⟩,
  ⟨978, 656, 6, 8, 86⟩,
  ⟨978, 658, 6, 8, 88⟩,
  ⟨978, 704, 4, 8, 82⟩,
  ⟨978, 706, 4, 8, 84⟩,
  ⟨978, 720, 4, 8, 84⟩,
  ⟨978, 768, 6, 8, 72⟩,
  ⟨978, 770, 6, 8, 86⟩,
  ⟨978, 784, 6, 8, 86⟩,
  ⟨978, 786, 6, 8, 88⟩,
  ⟨978, 832, 4, 8, 82⟩,
  ⟨978, 834, 4, 8, 84⟩,
  ⟨978, 848, 4, 8, 84⟩,
  ⟨978, 896, 4, 8, 82⟩,
  ⟨978, 898, 4, 8, 84⟩,
  ⟨978, 912, 4, 8, 84⟩,
  ⟨978, 960, 2, 8, 66⟩]

theorem erdos1011PriceS10A4L5Range978Keys : erdos1011PriceS10A4L5Range978Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range978Domain 978 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range978Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range978Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range978 {R J : Nat}
    (hR : 978 ≤ R ∧ R < 979) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range978Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range978Keys erdos1011PriceS10A4L5Range978Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range978
