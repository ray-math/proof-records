import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range175Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range175Table : List Erdos1011PriceWitness := [
  ⟨175, 1, 6, 4, 44⟩,
  ⟨175, 2, 6, 6, 44⟩,
  ⟨175, 4, 6, 6, 44⟩,
  ⟨175, 5, 6, 6, 70⟩,
  ⟨175, 8, 6, 4, 44⟩,
  ⟨175, 9, 6, 6, 70⟩,
  ⟨175, 10, 6, 6, 70⟩,
  ⟨175, 32, 6, 6, 44⟩,
  ⟨175, 33, 6, 6, 70⟩,
  ⟨175, 34, 6, 8, 68⟩,
  ⟨175, 36, 6, 8, 68⟩,
  ⟨175, 37, 4, 8, 82⟩,
  ⟨175, 40, 6, 6, 70⟩,
  ⟨175, 41, 6, 8, 84⟩,
  ⟨175, 42, 4, 8, 82⟩,
  ⟨175, 128, 6, 6, 44⟩,
  ⟨175, 129, 6, 6, 70⟩,
  ⟨175, 130, 6, 8, 68⟩,
  ⟨175, 132, 6, 8, 68⟩,
  ⟨175, 133, 4, 8, 82⟩,
  ⟨175, 136, 6, 6, 70⟩,
  ⟨175, 137, 6, 8, 84⟩,
  ⟨175, 138, 4, 8, 82⟩,
  ⟨175, 160, 6, 8, 68⟩,
  ⟨175, 161, 4, 8, 82⟩,
  ⟨175, 162, 4, 8, 74⟩,
  ⟨175, 164, 4, 8, 74⟩,
  ⟨175, 165, 4, 8, 76⟩,
  ⟨175, 168, 4, 8, 82⟩,
  ⟨175, 169, 4, 8, 84⟩,
  ⟨175, 170, 4, 8, 76⟩,
  ⟨176, 16, 8, 8, 24⟩,
  ⟨176, 32, 8, 8, 24⟩,
  ⟨176, 48, 8, 8, 32⟩,
  ⟨176, 128, 8, 8, 24⟩,
  ⟨176, 144, 8, 8, 32⟩,
  ⟨176, 160, 6, 8, 32⟩,
  ⟨176, 176, 0, 8, 24⟩,
  ⟨177, 1, 8, 8, 32⟩,
  ⟨177, 16, 8, 8, 32⟩,
  ⟨177, 32, 8, 8, 32⟩,
  ⟨177, 33, 8, 8, 48⟩,
  ⟨177, 48, 8, 8, 48⟩,
  ⟨177, 128, 8, 8, 32⟩,
  ⟨177, 129, 8, 8, 48⟩,
  ⟨177, 144, 8, 8, 48⟩,
  ⟨177, 160, 6, 8, 48⟩,
  ⟨177, 161, 6, 8, 46⟩,
  ⟨177, 176, 6, 8, 46⟩,
  ⟨178, 2, 8, 6, 32⟩,
  ⟨178, 16, 8, 6, 32⟩,
  ⟨178, 18, 8, 8, 48⟩,
  ⟨178, 32, 8, 8, 32⟩,
  ⟨178, 34, 8, 8, 48⟩,
  ⟨178, 48, 8, 8, 48⟩,
  ⟨178, 50, 8, 8, 48⟩,
  ⟨178, 128, 8, 8, 32⟩,
  ⟨178, 130, 8, 8, 48⟩,
  ⟨178, 144, 8, 8, 48⟩,
  ⟨178, 146, 8, 8, 48⟩,
  ⟨178, 160, 6, 8, 44⟩,
  ⟨178, 162, 6, 8, 44⟩,
  ⟨178, 176, 6, 8, 44⟩,
  ⟨178, 178, 0, 8, 32⟩]

theorem erdos1011PriceS9A4L5Range175Keys : erdos1011PriceS9A4L5Range175Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range175Domain 175 4 := by decide +kernel

theorem erdos1011PriceS9A4L5Range175Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range175Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range175 {R J : Nat}
    (hR : 175 ≤ R ∧ R < 179) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L5Range175Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range175Keys erdos1011PriceS9A4L5Range175Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range175
