import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range791Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range791Table : List Erdos1011PriceWitness := [
  ⟨791, 1, 8, 6, 48⟩,
  ⟨791, 2, 6, 8, 48⟩,
  ⟨791, 4, 8, 6, 46⟩,
  ⟨791, 5, 6, 6, 76⟩,
  ⟨791, 16, 8, 4, 46⟩,
  ⟨791, 17, 6, 6, 74⟩,
  ⟨791, 18, 6, 8, 74⟩,
  ⟨791, 20, 6, 6, 76⟩,
  ⟨791, 21, 6, 8, 90⟩,
  ⟨791, 256, 6, 8, 48⟩,
  ⟨791, 257, 6, 8, 72⟩,
  ⟨791, 258, 6, 8, 70⟩,
  ⟨791, 260, 6, 8, 74⟩,
  ⟨791, 261, 6, 8, 86⟩,
  ⟨791, 272, 6, 8, 74⟩,
  ⟨791, 273, 6, 8, 86⟩,
  ⟨791, 274, 6, 8, 84⟩,
  ⟨791, 276, 6, 8, 88⟩,
  ⟨791, 277, 6, 8, 88⟩,
  ⟨791, 512, 6, 8, 48⟩,
  ⟨791, 513, 6, 8, 72⟩,
  ⟨791, 514, 6, 8, 70⟩,
  ⟨791, 516, 6, 8, 74⟩,
  ⟨791, 517, 6, 8, 86⟩,
  ⟨791, 528, 6, 8, 74⟩,
  ⟨791, 529, 6, 8, 86⟩,
  ⟨791, 530, 6, 8, 84⟩,
  ⟨791, 532, 6, 8, 88⟩,
  ⟨791, 533, 6, 8, 88⟩,
  ⟨791, 768, 6, 8, 70⟩,
  ⟨791, 769, 6, 8, 82⟩,
  ⟨791, 770, 4, 8, 76⟩,
  ⟨791, 772, 6, 8, 84⟩,
  ⟨791, 773, 4, 8, 84⟩,
  ⟨791, 784, 6, 8, 84⟩,
  ⟨791, 785, 6, 8, 84⟩,
  ⟨791, 786, 4, 8, 78⟩,
  ⟨791, 788, 6, 8, 86⟩,
  ⟨792, 8, 8, 8, 32⟩,
  ⟨792, 16, 8, 8, 32⟩,
  ⟨792, 256, 8, 8, 32⟩,
  ⟨792, 264, 8, 8, 48⟩,
  ⟨792, 272, 8, 8, 48⟩,
  ⟨792, 512, 8, 8, 32⟩,
  ⟨792, 520, 8, 8, 48⟩,
  ⟨792, 528, 8, 8, 48⟩,
  ⟨792, 768, 8, 8, 48⟩,
  ⟨792, 776, 6, 8, 48⟩,
  ⟨792, 784, 6, 8, 48⟩,
  ⟨793, 1, 8, 6, 40⟩,
  ⟨793, 8, 8, 8, 40⟩,
  ⟨793, 9, 8, 8, 64⟩,
  ⟨793, 16, 8, 8, 40⟩,
  ⟨793, 17, 8, 8, 64⟩,
  ⟨793, 256, 8, 8, 40⟩,
  ⟨793, 257, 8, 8, 64⟩,
  ⟨793, 264, 8, 8, 64⟩,
  ⟨793, 265, 6, 8, 72⟩,
  ⟨793, 272, 8, 8, 64⟩,
  ⟨793, 273, 6, 8, 72⟩,
  ⟨793, 512, 8, 8, 40⟩,
  ⟨793, 513, 8, 8, 64⟩,
  ⟨793, 520, 8, 8, 64⟩,
  ⟨793, 521, 6, 8, 72⟩,
  ⟨793, 528, 8, 8, 64⟩,
  ⟨793, 529, 6, 8, 72⟩,
  ⟨793, 768, 6, 8, 62⟩,
  ⟨793, 769, 6, 8, 68⟩,
  ⟨793, 776, 6, 8, 66⟩,
  ⟨793, 777, 6, 8, 60⟩,
  ⟨793, 784, 6, 8, 66⟩,
  ⟨793, 785, 6, 8, 60⟩]

theorem erdos1011PriceS10A4L7Range791Keys : erdos1011PriceS10A4L7Range791Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range791Domain 791 3 := by decide +kernel

theorem erdos1011PriceS10A4L7Range791Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range791Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range791 {R J : Nat}
    (hR : 791 ≤ R ∧ R < 794) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range791Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range791Keys erdos1011PriceS10A4L7Range791Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range791
