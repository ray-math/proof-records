import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range206Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range206Table : List Erdos1011PriceWitness := [
  ⟨206, 2, 8, 6, 40⟩,
  ⟨206, 4, 8, 8, 40⟩,
  ⟨206, 8, 8, 6, 40⟩,
  ⟨206, 10, 6, 8, 64⟩,
  ⟨206, 64, 8, 8, 40⟩,
  ⟨206, 66, 6, 8, 62⟩,
  ⟨206, 68, 6, 8, 60⟩,
  ⟨206, 72, 6, 8, 62⟩,
  ⟨206, 74, 6, 8, 68⟩,
  ⟨206, 128, 8, 8, 40⟩,
  ⟨206, 130, 6, 8, 62⟩,
  ⟨206, 132, 6, 8, 60⟩,
  ⟨206, 136, 6, 8, 62⟩,
  ⟨206, 138, 6, 8, 68⟩,
  ⟨206, 192, 6, 8, 60⟩,
  ⟨206, 194, 6, 8, 66⟩,
  ⟨206, 196, 6, 8, 64⟩,
  ⟨206, 200, 6, 8, 66⟩,
  ⟨206, 202, 6, 8, 60⟩,
  ⟨207, 1, 6, 4, 44⟩,
  ⟨207, 2, 6, 6, 44⟩,
  ⟨207, 4, 6, 6, 44⟩,
  ⟨207, 5, 6, 6, 70⟩,
  ⟨207, 8, 6, 4, 44⟩,
  ⟨207, 9, 6, 6, 70⟩,
  ⟨207, 10, 6, 6, 70⟩,
  ⟨207, 64, 6, 6, 44⟩,
  ⟨207, 65, 6, 6, 70⟩,
  ⟨207, 66, 6, 8, 68⟩,
  ⟨207, 68, 6, 8, 68⟩,
  ⟨207, 69, 4, 8, 82⟩,
  ⟨207, 72, 6, 6, 70⟩,
  ⟨207, 73, 6, 8, 84⟩,
  ⟨207, 74, 4, 8, 82⟩,
  ⟨207, 128, 6, 6, 44⟩,
  ⟨207, 129, 6, 6, 70⟩,
  ⟨207, 130, 6, 8, 68⟩,
  ⟨207, 132, 6, 8, 68⟩,
  ⟨207, 133, 4, 8, 82⟩,
  ⟨207, 136, 6, 6, 70⟩,
  ⟨207, 137, 6, 8, 84⟩,
  ⟨207, 138, 4, 8, 82⟩,
  ⟨207, 192, 6, 8, 68⟩,
  ⟨207, 193, 4, 8, 82⟩,
  ⟨207, 194, 4, 8, 74⟩,
  ⟨207, 196, 4, 8, 74⟩,
  ⟨207, 197, 4, 8, 76⟩,
  ⟨207, 200, 4, 8, 82⟩,
  ⟨207, 201, 4, 8, 84⟩,
  ⟨207, 202, 4, 8, 76⟩,
  ⟨208, 16, 8, 8, 24⟩,
  ⟨208, 64, 8, 8, 24⟩,
  ⟨208, 80, 8, 8, 32⟩,
  ⟨208, 128, 8, 8, 24⟩,
  ⟨208, 144, 8, 8, 32⟩,
  ⟨208, 192, 6, 8, 32⟩,
  ⟨208, 208, 0, 8, 24⟩,
  ⟨209, 1, 8, 8, 32⟩,
  ⟨209, 16, 8, 8, 32⟩,
  ⟨209, 64, 8, 8, 32⟩,
  ⟨209, 65, 8, 8, 48⟩,
  ⟨209, 80, 8, 8, 48⟩,
  ⟨209, 128, 8, 8, 32⟩,
  ⟨209, 129, 8, 8, 48⟩,
  ⟨209, 144, 8, 8, 48⟩,
  ⟨209, 192, 6, 8, 48⟩,
  ⟨209, 193, 6, 8, 46⟩,
  ⟨209, 208, 6, 8, 46⟩]

theorem erdos1011PriceS9A4L5Range206Keys : erdos1011PriceS9A4L5Range206Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range206Domain 206 4 := by decide +kernel

theorem erdos1011PriceS9A4L5Range206Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range206Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range206 {R J : Nat}
    (hR : 206 ≤ R ∧ R < 210) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L5Range206Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range206Keys erdos1011PriceS9A4L5Range206Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range206
