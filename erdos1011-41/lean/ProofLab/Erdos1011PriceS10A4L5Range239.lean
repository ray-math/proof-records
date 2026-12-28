import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range239Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range239Table : List Erdos1011PriceWitness := [
  ⟨239, 1, 6, 4, 52⟩,
  ⟨239, 2, 6, 6, 52⟩,
  ⟨239, 4, 6, 6, 52⟩,
  ⟨239, 5, 6, 6, 84⟩,
  ⟨239, 8, 6, 4, 52⟩,
  ⟨239, 9, 6, 6, 84⟩,
  ⟨239, 10, 6, 6, 84⟩,
  ⟨239, 32, 6, 6, 52⟩,
  ⟨239, 33, 6, 6, 84⟩,
  ⟨239, 34, 6, 8, 82⟩,
  ⟨239, 36, 6, 8, 82⟩,
  ⟨239, 37, 6, 8, 102⟩,
  ⟨239, 40, 6, 6, 84⟩,
  ⟨239, 41, 6, 8, 104⟩,
  ⟨239, 42, 6, 8, 102⟩,
  ⟨239, 64, 6, 6, 52⟩,
  ⟨239, 65, 6, 6, 84⟩,
  ⟨239, 66, 6, 8, 82⟩,
  ⟨239, 68, 6, 8, 82⟩,
  ⟨239, 69, 6, 8, 102⟩,
  ⟨239, 72, 6, 6, 84⟩,
  ⟨239, 73, 6, 8, 104⟩,
  ⟨239, 74, 6, 8, 102⟩,
  ⟨239, 96, 6, 8, 82⟩,
  ⟨239, 97, 6, 8, 102⟩,
  ⟨239, 98, 4, 8, 96⟩,
  ⟨239, 100, 4, 8, 96⟩,
  ⟨239, 101, 4, 8, 102⟩,
  ⟨239, 104, 6, 8, 102⟩,
  ⟨239, 105, 4, 8, 110⟩,
  ⟨239, 106, 4, 8, 102⟩,
  ⟨239, 128, 6, 6, 52⟩,
  ⟨239, 129, 6, 6, 84⟩,
  ⟨239, 130, 6, 8, 82⟩,
  ⟨239, 132, 6, 8, 82⟩,
  ⟨239, 133, 6, 8, 102⟩,
  ⟨239, 136, 6, 6, 84⟩,
  ⟨239, 137, 6, 8, 104⟩,
  ⟨239, 138, 6, 8, 102⟩,
  ⟨239, 160, 6, 8, 82⟩,
  ⟨239, 161, 6, 8, 102⟩,
  ⟨239, 162, 4, 8, 96⟩,
  ⟨239, 164, 4, 8, 96⟩,
  ⟨239, 165, 4, 8, 102⟩,
  ⟨239, 168, 6, 8, 102⟩,
  ⟨239, 169, 4, 8, 110⟩,
  ⟨239, 170, 4, 8, 102⟩,
  ⟨239, 192, 6, 8, 82⟩,
  ⟨239, 193, 6, 8, 102⟩,
  ⟨239, 194, 4, 8, 96⟩,
  ⟨239, 196, 4, 8, 96⟩,
  ⟨239, 197, 4, 8, 102⟩,
  ⟨239, 200, 6, 8, 102⟩,
  ⟨239, 201, 4, 8, 110⟩,
  ⟨239, 202, 4, 8, 102⟩,
  ⟨239, 224, 4, 8, 96⟩,
  ⟨239, 225, 4, 8, 102⟩,
  ⟨239, 226, 4, 8, 94⟩,
  ⟨239, 228, 4, 8, 94⟩,
  ⟨239, 232, 4, 8, 102⟩,
  ⟨240, 16, 8, 8, 32⟩,
  ⟨240, 32, 8, 8, 32⟩,
  ⟨240, 48, 8, 8, 48⟩,
  ⟨240, 64, 8, 8, 32⟩,
  ⟨240, 80, 8, 8, 48⟩,
  ⟨240, 96, 8, 8, 48⟩,
  ⟨240, 112, 8, 8, 48⟩,
  ⟨240, 128, 8, 8, 32⟩,
  ⟨240, 144, 8, 8, 48⟩,
  ⟨240, 160, 8, 8, 48⟩,
  ⟨240, 176, 8, 8, 48⟩,
  ⟨240, 192, 8, 8, 48⟩,
  ⟨240, 208, 8, 8, 48⟩,
  ⟨240, 224, 6, 8, 46⟩,
  ⟨240, 240, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L5Range239Keys : erdos1011PriceS10A4L5Range239Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range239Domain 239 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range239Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range239Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range239 {R J : Nat}
    (hR : 239 ≤ R ∧ R < 241) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range239Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range239Keys erdos1011PriceS10A4L5Range239Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range239
