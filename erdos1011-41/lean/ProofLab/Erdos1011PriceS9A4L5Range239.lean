import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range239Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range239Table : List Erdos1011PriceWitness := [
  ⟨239, 1, 4, 2, 38⟩,
  ⟨239, 2, 4, 4, 38⟩,
  ⟨239, 4, 4, 4, 38⟩,
  ⟨239, 5, 4, 4, 60⟩,
  ⟨239, 8, 4, 2, 38⟩,
  ⟨239, 9, 4, 4, 60⟩,
  ⟨239, 10, 4, 4, 60⟩,
  ⟨239, 32, 4, 4, 38⟩,
  ⟨239, 33, 4, 4, 60⟩,
  ⟨239, 34, 4, 6, 60⟩,
  ⟨239, 36, 4, 6, 60⟩,
  ⟨239, 37, 4, 6, 76⟩,
  ⟨239, 40, 4, 4, 60⟩,
  ⟨239, 41, 4, 6, 76⟩,
  ⟨239, 42, 4, 6, 76⟩,
  ⟨239, 64, 4, 4, 38⟩,
  ⟨239, 65, 4, 4, 60⟩,
  ⟨239, 66, 4, 6, 60⟩,
  ⟨239, 68, 4, 6, 60⟩,
  ⟨239, 69, 4, 6, 76⟩,
  ⟨239, 72, 4, 4, 60⟩,
  ⟨239, 73, 4, 6, 76⟩,
  ⟨239, 74, 4, 6, 76⟩,
  ⟨239, 96, 4, 6, 60⟩,
  ⟨239, 97, 4, 6, 76⟩,
  ⟨239, 98, 3, 8, 74⟩,
  ⟨239, 100, 3, 8, 74⟩,
  ⟨239, 101, 3, 8, 81⟩,
  ⟨239, 104, 4, 6, 76⟩,
  ⟨239, 105, 4, 8, 86⟩,
  ⟨239, 106, 3, 8, 81⟩,
  ⟨239, 128, 4, 4, 38⟩,
  ⟨239, 129, 4, 4, 60⟩,
  ⟨239, 130, 4, 6, 60⟩,
  ⟨239, 132, 4, 6, 60⟩,
  ⟨239, 133, 4, 6, 76⟩,
  ⟨239, 136, 4, 4, 60⟩,
  ⟨239, 137, 4, 6, 76⟩,
  ⟨239, 138, 4, 6, 76⟩,
  ⟨239, 160, 4, 6, 60⟩,
  ⟨239, 161, 4, 6, 76⟩,
  ⟨239, 162, 3, 8, 74⟩,
  ⟨239, 164, 3, 8, 74⟩,
  ⟨239, 165, 3, 8, 81⟩,
  ⟨239, 168, 4, 6, 76⟩,
  ⟨239, 169, 4, 8, 86⟩,
  ⟨239, 170, 3, 8, 81⟩,
  ⟨239, 192, 4, 6, 60⟩,
  ⟨239, 193, 4, 6, 76⟩,
  ⟨239, 194, 3, 8, 74⟩,
  ⟨239, 196, 3, 8, 74⟩,
  ⟨239, 197, 3, 8, 81⟩,
  ⟨239, 200, 4, 6, 76⟩,
  ⟨239, 201, 4, 8, 86⟩,
  ⟨239, 202, 3, 8, 81⟩,
  ⟨239, 224, 3, 8, 72⟩,
  ⟨239, 225, 2, 8, 76⟩,
  ⟨239, 226, 2, 8, 72⟩,
  ⟨239, 228, 2, 8, 72⟩,
  ⟨239, 232, 2, 8, 76⟩,
  ⟨240, 16, 8, 6, 30⟩,
  ⟨240, 32, 8, 8, 32⟩,
  ⟨240, 48, 8, 8, 48⟩,
  ⟨240, 64, 8, 8, 32⟩,
  ⟨240, 80, 8, 8, 48⟩,
  ⟨240, 96, 6, 8, 46⟩,
  ⟨240, 112, 6, 8, 48⟩,
  ⟨240, 128, 8, 8, 32⟩,
  ⟨240, 144, 8, 8, 48⟩,
  ⟨240, 160, 6, 8, 46⟩,
  ⟨240, 176, 6, 8, 48⟩,
  ⟨240, 192, 6, 8, 46⟩,
  ⟨240, 208, 6, 8, 48⟩,
  ⟨240, 224, 4, 8, 40⟩,
  ⟨240, 240, 0, 8, 32⟩]

theorem erdos1011PriceS9A4L5Range239Keys : erdos1011PriceS9A4L5Range239Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range239Domain 239 2 := by decide +kernel

theorem erdos1011PriceS9A4L5Range239Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range239Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range239 {R J : Nat}
    (hR : 239 ≤ R ∧ R < 241) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L5Range239Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range239Keys erdos1011PriceS9A4L5Range239Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range239
