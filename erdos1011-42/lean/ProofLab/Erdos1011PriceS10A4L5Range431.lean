import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range431Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range431Table : List Erdos1011PriceWitness := [
  ⟨431, 1, 6, 4, 52⟩,
  ⟨431, 2, 6, 6, 52⟩,
  ⟨431, 4, 6, 6, 52⟩,
  ⟨431, 5, 6, 6, 84⟩,
  ⟨431, 8, 6, 4, 52⟩,
  ⟨431, 9, 6, 6, 84⟩,
  ⟨431, 10, 6, 6, 84⟩,
  ⟨431, 32, 6, 6, 52⟩,
  ⟨431, 33, 6, 6, 84⟩,
  ⟨431, 34, 6, 8, 82⟩,
  ⟨431, 36, 6, 8, 82⟩,
  ⟨431, 37, 6, 8, 102⟩,
  ⟨431, 40, 6, 6, 84⟩,
  ⟨431, 41, 6, 8, 104⟩,
  ⟨431, 42, 6, 8, 102⟩,
  ⟨431, 128, 6, 6, 52⟩,
  ⟨431, 129, 6, 6, 84⟩,
  ⟨431, 130, 6, 8, 82⟩,
  ⟨431, 132, 6, 8, 82⟩,
  ⟨431, 133, 6, 8, 102⟩,
  ⟨431, 136, 6, 6, 84⟩,
  ⟨431, 137, 6, 8, 104⟩,
  ⟨431, 138, 6, 8, 102⟩,
  ⟨431, 160, 6, 8, 82⟩,
  ⟨431, 161, 6, 8, 102⟩,
  ⟨431, 162, 4, 8, 96⟩,
  ⟨431, 164, 4, 8, 96⟩,
  ⟨431, 165, 4, 8, 102⟩,
  ⟨431, 168, 6, 8, 102⟩,
  ⟨431, 169, 4, 8, 110⟩,
  ⟨431, 170, 4, 8, 102⟩,
  ⟨431, 256, 6, 6, 52⟩,
  ⟨431, 257, 6, 6, 84⟩,
  ⟨431, 258, 6, 8, 82⟩,
  ⟨431, 260, 6, 8, 82⟩,
  ⟨431, 261, 6, 8, 102⟩,
  ⟨431, 264, 6, 6, 84⟩,
  ⟨431, 265, 6, 8, 104⟩,
  ⟨431, 266, 6, 8, 102⟩,
  ⟨431, 288, 6, 8, 82⟩,
  ⟨431, 289, 6, 8, 102⟩,
  ⟨431, 290, 4, 8, 96⟩,
  ⟨431, 292, 4, 8, 96⟩,
  ⟨431, 293, 4, 8, 102⟩,
  ⟨431, 296, 6, 8, 102⟩,
  ⟨431, 297, 4, 8, 110⟩,
  ⟨431, 298, 4, 8, 102⟩,
  ⟨431, 384, 6, 8, 82⟩,
  ⟨431, 385, 6, 8, 102⟩,
  ⟨431, 386, 4, 8, 96⟩,
  ⟨431, 388, 4, 8, 96⟩,
  ⟨431, 389, 4, 8, 102⟩,
  ⟨431, 392, 6, 8, 102⟩,
  ⟨431, 393, 4, 8, 110⟩,
  ⟨431, 394, 4, 8, 102⟩,
  ⟨431, 416, 4, 8, 96⟩,
  ⟨431, 417, 4, 8, 102⟩,
  ⟨431, 418, 4, 8, 94⟩,
  ⟨431, 420, 4, 8, 94⟩,
  ⟨431, 424, 4, 8, 102⟩,
  ⟨432, 16, 8, 8, 32⟩,
  ⟨432, 32, 8, 8, 32⟩,
  ⟨432, 48, 8, 8, 48⟩,
  ⟨432, 128, 8, 8, 32⟩,
  ⟨432, 144, 8, 8, 48⟩,
  ⟨432, 160, 8, 8, 48⟩,
  ⟨432, 176, 8, 8, 48⟩,
  ⟨432, 256, 8, 8, 32⟩,
  ⟨432, 272, 8, 8, 48⟩,
  ⟨432, 288, 8, 8, 48⟩,
  ⟨432, 304, 8, 8, 48⟩,
  ⟨432, 384, 8, 8, 48⟩,
  ⟨432, 400, 8, 8, 48⟩,
  ⟨432, 416, 6, 8, 46⟩,
  ⟨432, 432, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L5Range431Keys : erdos1011PriceS10A4L5Range431Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range431Domain 431 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range431Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range431Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range431 {R J : Nat}
    (hR : 431 ≤ R ∧ R < 433) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range431Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range431Keys erdos1011PriceS10A4L5Range431Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range431
