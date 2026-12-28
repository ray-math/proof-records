import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range960Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range960Table : List Erdos1011PriceWitness := [
  ⟨960, 64, 8, 8, 32⟩,
  ⟨960, 128, 8, 8, 32⟩,
  ⟨960, 192, 8, 8, 48⟩,
  ⟨960, 256, 8, 8, 32⟩,
  ⟨960, 320, 8, 8, 48⟩,
  ⟨960, 384, 8, 8, 48⟩,
  ⟨960, 448, 8, 8, 48⟩,
  ⟨960, 512, 8, 8, 32⟩,
  ⟨960, 576, 8, 8, 48⟩,
  ⟨960, 640, 8, 8, 48⟩,
  ⟨960, 704, 8, 8, 48⟩,
  ⟨960, 768, 8, 8, 48⟩,
  ⟨960, 832, 8, 8, 48⟩,
  ⟨960, 896, 8, 8, 48⟩,
  ⟨960, 960, 0, 8, 32⟩,
  ⟨961, 1, 8, 6, 38⟩,
  ⟨961, 64, 8, 8, 40⟩,
  ⟨961, 65, 8, 8, 64⟩,
  ⟨961, 128, 8, 8, 40⟩,
  ⟨961, 129, 8, 8, 64⟩,
  ⟨961, 192, 6, 8, 64⟩,
  ⟨961, 193, 6, 8, 72⟩,
  ⟨961, 256, 8, 8, 40⟩,
  ⟨961, 257, 8, 8, 64⟩,
  ⟨961, 320, 6, 8, 64⟩,
  ⟨961, 321, 6, 8, 72⟩,
  ⟨961, 384, 6, 8, 64⟩,
  ⟨961, 385, 6, 8, 72⟩,
  ⟨961, 448, 6, 8, 66⟩,
  ⟨961, 449, 6, 8, 62⟩,
  ⟨961, 512, 8, 8, 40⟩,
  ⟨961, 513, 8, 8, 64⟩,
  ⟨961, 576, 6, 8, 64⟩,
  ⟨961, 577, 6, 8, 72⟩,
  ⟨961, 640, 6, 8, 64⟩,
  ⟨961, 641, 6, 8, 72⟩,
  ⟨961, 704, 6, 8, 66⟩,
  ⟨961, 705, 6, 8, 62⟩,
  ⟨961, 768, 6, 8, 64⟩,
  ⟨961, 769, 6, 8, 72⟩,
  ⟨961, 832, 6, 8, 66⟩,
  ⟨961, 833, 6, 8, 62⟩,
  ⟨961, 896, 6, 8, 66⟩,
  ⟨961, 897, 6, 8, 62⟩,
  ⟨961, 960, 4, 8, 52⟩,
  ⟨962, 2, 8, 6, 38⟩,
  ⟨962, 64, 8, 8, 40⟩,
  ⟨962, 66, 8, 8, 64⟩,
  ⟨962, 128, 8, 8, 40⟩,
  ⟨962, 130, 8, 8, 64⟩,
  ⟨962, 192, 6, 8, 64⟩,
  ⟨962, 194, 6, 8, 72⟩,
  ⟨962, 256, 8, 8, 40⟩,
  ⟨962, 258, 8, 8, 64⟩,
  ⟨962, 320, 6, 8, 64⟩,
  ⟨962, 322, 6, 8, 72⟩,
  ⟨962, 384, 6, 8, 64⟩,
  ⟨962, 386, 6, 8, 72⟩,
  ⟨962, 448, 6, 8, 66⟩,
  ⟨962, 450, 6, 8, 62⟩,
  ⟨962, 512, 8, 8, 40⟩,
  ⟨962, 514, 8, 8, 64⟩,
  ⟨962, 576, 6, 8, 64⟩,
  ⟨962, 578, 6, 8, 72⟩,
  ⟨962, 640, 6, 8, 64⟩,
  ⟨962, 642, 6, 8, 72⟩,
  ⟨962, 704, 6, 8, 66⟩,
  ⟨962, 706, 6, 8, 62⟩,
  ⟨962, 768, 6, 8, 64⟩,
  ⟨962, 770, 6, 8, 72⟩,
  ⟨962, 832, 6, 8, 66⟩,
  ⟨962, 834, 6, 8, 62⟩,
  ⟨962, 896, 6, 8, 66⟩,
  ⟨962, 898, 6, 8, 62⟩,
  ⟨962, 960, 4, 8, 52⟩]

theorem erdos1011PriceS10A4L5Range960Keys : erdos1011PriceS10A4L5Range960Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range960Domain 960 3 := by decide +kernel

theorem erdos1011PriceS10A4L5Range960Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range960Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range960 {R J : Nat}
    (hR : 960 ≤ R ∧ R < 963) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range960Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range960Keys erdos1011PriceS10A4L5Range960Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range960
