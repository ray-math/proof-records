import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range864Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range864Table : List Erdos1011PriceWitness := [
  ⟨864, 32, 8, 8, 32⟩,
  ⟨864, 64, 8, 8, 32⟩,
  ⟨864, 256, 8, 8, 32⟩,
  ⟨864, 288, 8, 8, 48⟩,
  ⟨864, 320, 8, 8, 48⟩,
  ⟨864, 512, 8, 8, 32⟩,
  ⟨864, 544, 8, 8, 48⟩,
  ⟨864, 576, 8, 8, 48⟩,
  ⟨864, 768, 8, 8, 48⟩,
  ⟨864, 800, 6, 8, 48⟩,
  ⟨864, 832, 6, 8, 48⟩,
  ⟨865, 1, 8, 6, 40⟩,
  ⟨865, 32, 8, 6, 40⟩,
  ⟨865, 33, 8, 8, 64⟩,
  ⟨865, 64, 8, 8, 40⟩,
  ⟨865, 256, 8, 8, 40⟩,
  ⟨865, 257, 8, 8, 64⟩,
  ⟨865, 288, 8, 8, 64⟩,
  ⟨865, 289, 6, 8, 72⟩,
  ⟨865, 320, 6, 8, 62⟩,
  ⟨865, 512, 8, 8, 40⟩,
  ⟨865, 513, 8, 8, 64⟩,
  ⟨865, 544, 8, 8, 64⟩,
  ⟨865, 545, 6, 8, 72⟩,
  ⟨865, 576, 6, 8, 62⟩,
  ⟨865, 768, 6, 8, 62⟩,
  ⟨865, 769, 6, 8, 68⟩,
  ⟨865, 800, 6, 8, 68⟩,
  ⟨865, 801, 6, 8, 62⟩,
  ⟨865, 832, 6, 8, 64⟩,
  ⟨866, 2, 8, 6, 38⟩,
  ⟨866, 32, 8, 8, 40⟩,
  ⟨866, 34, 8, 8, 64⟩,
  ⟨866, 64, 8, 6, 40⟩,
  ⟨866, 66, 8, 8, 64⟩,
  ⟨866, 256, 8, 8, 40⟩,
  ⟨866, 258, 8, 8, 64⟩,
  ⟨866, 288, 6, 8, 64⟩,
  ⟨866, 290, 6, 8, 72⟩,
  ⟨866, 320, 8, 8, 64⟩,
  ⟨866, 322, 8, 8, 72⟩,
  ⟨866, 512, 8, 8, 40⟩,
  ⟨866, 514, 8, 8, 64⟩,
  ⟨866, 544, 6, 8, 64⟩,
  ⟨866, 546, 6, 8, 72⟩,
  ⟨866, 576, 8, 8, 64⟩,
  ⟨866, 578, 8, 8, 72⟩,
  ⟨866, 768, 6, 8, 58⟩,
  ⟨866, 770, 6, 8, 66⟩,
  ⟨866, 800, 6, 8, 62⟩,
  ⟨866, 802, 6, 8, 58⟩,
  ⟨866, 832, 6, 8, 64⟩,
  ⟨866, 834, 6, 8, 60⟩]

theorem erdos1011PriceS10A4L7Range864Keys : erdos1011PriceS10A4L7Range864Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range864Domain 864 3 := by decide +kernel

theorem erdos1011PriceS10A4L7Range864Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range864Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range864 {R J : Nat}
    (hR : 864 ≤ R ∧ R < 867) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range864Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range864Keys erdos1011PriceS10A4L7Range864Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range864
