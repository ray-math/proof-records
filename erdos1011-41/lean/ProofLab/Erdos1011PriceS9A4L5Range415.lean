import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range415Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range415Table : List Erdos1011PriceWitness := [
  ⟨415, 1, 4, 4, 42⟩,
  ⟨415, 2, 4, 4, 42⟩,
  ⟨415, 4, 4, 4, 42⟩,
  ⟨415, 5, 4, 6, 64⟩,
  ⟨415, 8, 4, 4, 42⟩,
  ⟨415, 9, 4, 6, 64⟩,
  ⟨415, 10, 4, 6, 64⟩,
  ⟨415, 16, 4, 4, 42⟩,
  ⟨415, 18, 4, 6, 64⟩,
  ⟨415, 20, 4, 6, 64⟩,
  ⟨415, 128, 4, 4, 42⟩,
  ⟨415, 129, 4, 6, 64⟩,
  ⟨415, 130, 4, 6, 64⟩,
  ⟨415, 132, 4, 6, 64⟩,
  ⟨415, 133, 4, 8, 80⟩,
  ⟨415, 136, 4, 6, 64⟩,
  ⟨415, 137, 4, 8, 80⟩,
  ⟨415, 138, 4, 8, 80⟩,
  ⟨415, 144, 4, 6, 64⟩,
  ⟨415, 146, 4, 8, 80⟩,
  ⟨415, 148, 4, 8, 80⟩,
  ⟨415, 256, 4, 4, 42⟩,
  ⟨415, 257, 4, 6, 64⟩,
  ⟨415, 258, 4, 6, 64⟩,
  ⟨415, 260, 4, 6, 64⟩,
  ⟨415, 261, 4, 8, 80⟩,
  ⟨415, 264, 4, 6, 64⟩,
  ⟨415, 265, 4, 8, 80⟩,
  ⟨415, 266, 4, 8, 80⟩,
  ⟨415, 272, 4, 6, 64⟩,
  ⟨415, 274, 4, 8, 80⟩,
  ⟨415, 276, 4, 8, 80⟩,
  ⟨415, 384, 4, 6, 64⟩,
  ⟨415, 385, 4, 8, 80⟩,
  ⟨415, 386, 4, 8, 80⟩,
  ⟨415, 388, 4, 8, 80⟩,
  ⟨415, 389, 4, 8, 86⟩,
  ⟨415, 392, 4, 8, 80⟩,
  ⟨415, 393, 4, 8, 86⟩,
  ⟨415, 394, 4, 8, 86⟩,
  ⟨415, 400, 4, 8, 80⟩,
  ⟨415, 402, 4, 8, 86⟩,
  ⟨415, 404, 4, 8, 86⟩,
  ⟨416, 32, 8, 8, 24⟩,
  ⟨416, 128, 8, 8, 24⟩,
  ⟨416, 160, 8, 8, 32⟩,
  ⟨416, 256, 8, 8, 24⟩,
  ⟨416, 288, 8, 8, 32⟩,
  ⟨416, 384, 8, 8, 32⟩,
  ⟨416, 416, 0, 8, 24⟩,
  ⟨417, 1, 8, 6, 30⟩,
  ⟨417, 32, 8, 8, 32⟩,
  ⟨417, 33, 8, 8, 48⟩,
  ⟨417, 128, 8, 8, 32⟩,
  ⟨417, 129, 8, 8, 48⟩,
  ⟨417, 160, 6, 8, 46⟩,
  ⟨417, 161, 6, 8, 48⟩,
  ⟨417, 256, 8, 8, 32⟩,
  ⟨417, 257, 8, 8, 48⟩,
  ⟨417, 288, 6, 8, 46⟩,
  ⟨417, 289, 6, 8, 48⟩,
  ⟨417, 384, 6, 8, 46⟩,
  ⟨417, 385, 6, 8, 48⟩,
  ⟨417, 416, 4, 8, 40⟩,
  ⟨417, 417, 0, 8, 32⟩,
  ⟨418, 2, 8, 6, 30⟩,
  ⟨418, 32, 8, 8, 32⟩,
  ⟨418, 34, 8, 8, 48⟩,
  ⟨418, 128, 8, 8, 32⟩,
  ⟨418, 130, 8, 8, 48⟩,
  ⟨418, 160, 6, 8, 46⟩,
  ⟨418, 162, 6, 8, 48⟩,
  ⟨418, 256, 8, 8, 32⟩,
  ⟨418, 258, 8, 8, 48⟩,
  ⟨418, 288, 6, 8, 46⟩,
  ⟨418, 290, 6, 8, 48⟩,
  ⟨418, 384, 6, 8, 46⟩,
  ⟨418, 386, 6, 8, 48⟩,
  ⟨418, 416, 4, 8, 40⟩,
  ⟨418, 418, 0, 8, 32⟩]

theorem erdos1011PriceS9A4L5Range415Keys : erdos1011PriceS9A4L5Range415Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range415Domain 415 4 := by decide +kernel

theorem erdos1011PriceS9A4L5Range415Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range415Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range415 {R J : Nat}
    (hR : 415 ≤ R ∧ R < 419) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L5Range415Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range415Keys erdos1011PriceS9A4L5Range415Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range415
