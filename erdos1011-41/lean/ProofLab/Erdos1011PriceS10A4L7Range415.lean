import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range415Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range415Table : List Erdos1011PriceWitness := [
  ⟨415, 1, 6, 4, 42⟩,
  ⟨415, 2, 6, 6, 42⟩,
  ⟨415, 4, 6, 6, 42⟩,
  ⟨415, 5, 4, 6, 72⟩,
  ⟨415, 8, 6, 6, 42⟩,
  ⟨415, 9, 4, 6, 72⟩,
  ⟨415, 10, 4, 6, 72⟩,
  ⟨415, 16, 6, 4, 42⟩,
  ⟨415, 17, 4, 6, 72⟩,
  ⟨415, 18, 4, 6, 72⟩,
  ⟨415, 20, 4, 6, 72⟩,
  ⟨415, 21, 4, 6, 88⟩,
  ⟨415, 128, 6, 6, 42⟩,
  ⟨415, 129, 4, 6, 72⟩,
  ⟨415, 130, 4, 6, 72⟩,
  ⟨415, 132, 4, 6, 72⟩,
  ⟨415, 133, 4, 8, 86⟩,
  ⟨415, 136, 4, 6, 72⟩,
  ⟨415, 137, 4, 8, 86⟩,
  ⟨415, 138, 4, 8, 84⟩,
  ⟨415, 144, 4, 6, 72⟩,
  ⟨415, 145, 4, 6, 88⟩,
  ⟨415, 146, 4, 8, 86⟩,
  ⟨415, 148, 4, 8, 86⟩,
  ⟨415, 149, 4, 8, 92⟩,
  ⟨415, 256, 6, 6, 42⟩,
  ⟨415, 257, 4, 6, 72⟩,
  ⟨415, 258, 4, 6, 72⟩,
  ⟨415, 260, 4, 6, 72⟩,
  ⟨415, 261, 4, 8, 86⟩,
  ⟨415, 264, 4, 6, 72⟩,
  ⟨415, 265, 4, 8, 86⟩,
  ⟨415, 266, 4, 8, 84⟩,
  ⟨415, 272, 4, 6, 72⟩,
  ⟨415, 273, 4, 6, 88⟩,
  ⟨415, 274, 4, 8, 86⟩,
  ⟨415, 276, 4, 8, 86⟩,
  ⟨415, 277, 4, 8, 92⟩,
  ⟨415, 384, 4, 6, 72⟩,
  ⟨415, 385, 4, 8, 86⟩,
  ⟨415, 386, 4, 8, 84⟩,
  ⟨415, 388, 4, 8, 84⟩,
  ⟨415, 389, 4, 8, 90⟩,
  ⟨415, 392, 4, 8, 84⟩,
  ⟨415, 393, 4, 8, 90⟩,
  ⟨415, 394, 4, 8, 88⟩,
  ⟨415, 400, 4, 8, 86⟩,
  ⟨415, 401, 4, 8, 92⟩,
  ⟨415, 402, 4, 8, 90⟩,
  ⟨415, 404, 4, 8, 90⟩,
  ⟨416, 32, 8, 8, 24⟩,
  ⟨416, 128, 8, 8, 24⟩,
  ⟨416, 160, 8, 8, 32⟩,
  ⟨416, 256, 8, 8, 24⟩,
  ⟨416, 288, 8, 8, 32⟩,
  ⟨416, 384, 8, 8, 32⟩,
  ⟨416, 416, 0, 8, 24⟩,
  ⟨417, 1, 8, 6, 32⟩,
  ⟨417, 32, 8, 6, 32⟩,
  ⟨417, 33, 8, 8, 48⟩,
  ⟨417, 128, 8, 8, 32⟩,
  ⟨417, 129, 8, 8, 48⟩,
  ⟨417, 160, 8, 8, 48⟩,
  ⟨417, 161, 8, 8, 48⟩,
  ⟨417, 256, 8, 8, 32⟩,
  ⟨417, 257, 8, 8, 48⟩,
  ⟨417, 288, 8, 8, 48⟩,
  ⟨417, 289, 8, 8, 48⟩,
  ⟨417, 384, 6, 8, 44⟩,
  ⟨417, 385, 6, 8, 44⟩,
  ⟨417, 416, 6, 8, 44⟩,
  ⟨417, 417, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L7Range415Keys : erdos1011PriceS10A4L7Range415Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range415Domain 415 3 := by decide +kernel

theorem erdos1011PriceS10A4L7Range415Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range415Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range415 {R J : Nat}
    (hR : 415 ≤ R ∧ R < 418) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range415Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range415Keys erdos1011PriceS10A4L7Range415Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range415
