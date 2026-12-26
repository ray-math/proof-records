import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range415Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range415Table : List Erdos1011PriceWitness := [
  ⟨415, 1, 6, 6, 56⟩,
  ⟨415, 2, 6, 6, 56⟩,
  ⟨415, 4, 6, 6, 56⟩,
  ⟨415, 5, 6, 8, 86⟩,
  ⟨415, 8, 6, 6, 56⟩,
  ⟨415, 9, 6, 8, 86⟩,
  ⟨415, 10, 6, 8, 86⟩,
  ⟨415, 16, 6, 6, 56⟩,
  ⟨415, 18, 6, 8, 86⟩,
  ⟨415, 20, 6, 8, 86⟩,
  ⟨415, 128, 6, 6, 56⟩,
  ⟨415, 129, 6, 8, 86⟩,
  ⟨415, 130, 6, 8, 86⟩,
  ⟨415, 132, 6, 8, 86⟩,
  ⟨415, 133, 6, 8, 104⟩,
  ⟨415, 136, 6, 8, 86⟩,
  ⟨415, 137, 6, 8, 104⟩,
  ⟨415, 138, 6, 8, 104⟩,
  ⟨415, 144, 6, 8, 86⟩,
  ⟨415, 146, 6, 8, 104⟩,
  ⟨415, 148, 6, 8, 104⟩,
  ⟨415, 256, 6, 6, 56⟩,
  ⟨415, 257, 6, 8, 86⟩,
  ⟨415, 258, 6, 8, 86⟩,
  ⟨415, 260, 6, 8, 86⟩,
  ⟨415, 261, 6, 8, 104⟩,
  ⟨415, 264, 6, 8, 86⟩,
  ⟨415, 265, 6, 8, 104⟩,
  ⟨415, 266, 6, 8, 104⟩,
  ⟨415, 272, 6, 8, 86⟩,
  ⟨415, 274, 6, 8, 104⟩,
  ⟨415, 276, 6, 8, 104⟩,
  ⟨415, 384, 6, 8, 86⟩,
  ⟨415, 385, 6, 8, 104⟩,
  ⟨415, 386, 6, 8, 104⟩,
  ⟨415, 388, 6, 8, 104⟩,
  ⟨415, 389, 4, 8, 110⟩,
  ⟨415, 392, 6, 8, 104⟩,
  ⟨415, 393, 4, 8, 110⟩,
  ⟨415, 394, 4, 8, 110⟩,
  ⟨415, 400, 6, 8, 104⟩,
  ⟨415, 402, 4, 8, 110⟩,
  ⟨415, 404, 4, 8, 110⟩,
  ⟨416, 32, 8, 8, 24⟩,
  ⟨416, 128, 8, 8, 24⟩,
  ⟨416, 160, 8, 8, 32⟩,
  ⟨416, 256, 8, 8, 24⟩,
  ⟨416, 288, 8, 8, 32⟩,
  ⟨416, 384, 8, 8, 32⟩,
  ⟨416, 416, 0, 8, 24⟩,
  ⟨417, 1, 8, 8, 32⟩,
  ⟨417, 32, 8, 8, 32⟩,
  ⟨417, 33, 8, 8, 48⟩,
  ⟨417, 128, 8, 8, 32⟩,
  ⟨417, 129, 8, 8, 48⟩,
  ⟨417, 160, 8, 8, 48⟩,
  ⟨417, 161, 8, 8, 48⟩,
  ⟨417, 256, 8, 8, 32⟩,
  ⟨417, 257, 8, 8, 48⟩,
  ⟨417, 288, 8, 8, 48⟩,
  ⟨417, 289, 8, 8, 48⟩,
  ⟨417, 384, 8, 8, 48⟩,
  ⟨417, 385, 8, 8, 48⟩,
  ⟨417, 416, 6, 8, 46⟩,
  ⟨417, 417, 0, 8, 32⟩,
  ⟨418, 2, 8, 8, 32⟩,
  ⟨418, 32, 8, 8, 32⟩,
  ⟨418, 34, 8, 8, 48⟩,
  ⟨418, 128, 8, 8, 32⟩,
  ⟨418, 130, 8, 8, 48⟩,
  ⟨418, 160, 8, 8, 48⟩,
  ⟨418, 162, 8, 8, 48⟩,
  ⟨418, 256, 8, 8, 32⟩,
  ⟨418, 258, 8, 8, 48⟩,
  ⟨418, 288, 8, 8, 48⟩,
  ⟨418, 290, 8, 8, 48⟩,
  ⟨418, 384, 8, 8, 48⟩,
  ⟨418, 386, 8, 8, 48⟩,
  ⟨418, 416, 6, 8, 46⟩,
  ⟨418, 418, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L5Range415Keys : erdos1011PriceS10A4L5Range415Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range415Domain 415 4 := by decide +kernel

theorem erdos1011PriceS10A4L5Range415Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range415Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range415 {R J : Nat}
    (hR : 415 ≤ R ∧ R < 419) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range415Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range415Keys erdos1011PriceS10A4L5Range415Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range415
