import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range960Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range960Table : List Erdos1011PriceWitness := [
  ⟨960, 64, 8, 6, 30⟩,
  ⟨960, 128, 8, 8, 32⟩,
  ⟨960, 192, 8, 8, 48⟩,
  ⟨960, 256, 8, 8, 32⟩,
  ⟨960, 320, 8, 8, 48⟩,
  ⟨960, 384, 6, 8, 48⟩,
  ⟨960, 448, 8, 8, 48⟩,
  ⟨960, 512, 8, 8, 32⟩,
  ⟨960, 576, 8, 8, 48⟩,
  ⟨960, 640, 6, 8, 48⟩,
  ⟨960, 704, 8, 8, 48⟩,
  ⟨960, 768, 6, 8, 48⟩,
  ⟨960, 832, 8, 8, 48⟩,
  ⟨960, 896, 4, 8, 42⟩,
  ⟨960, 960, 0, 8, 32⟩,
  ⟨961, 1, 6, 6, 36⟩,
  ⟨961, 64, 6, 6, 36⟩,
  ⟨961, 128, 6, 6, 36⟩,
  ⟨961, 129, 6, 8, 56⟩,
  ⟨961, 192, 6, 8, 56⟩,
  ⟨961, 256, 6, 6, 36⟩,
  ⟨961, 257, 6, 8, 56⟩,
  ⟨961, 320, 6, 8, 56⟩,
  ⟨961, 384, 6, 8, 54⟩,
  ⟨961, 385, 6, 8, 62⟩,
  ⟨961, 448, 6, 8, 62⟩,
  ⟨961, 512, 6, 6, 36⟩,
  ⟨961, 513, 6, 8, 56⟩,
  ⟨961, 576, 6, 8, 56⟩,
  ⟨961, 640, 6, 8, 54⟩,
  ⟨961, 641, 6, 8, 62⟩,
  ⟨961, 704, 6, 8, 62⟩,
  ⟨961, 768, 6, 8, 54⟩,
  ⟨961, 769, 6, 8, 62⟩,
  ⟨961, 832, 6, 8, 62⟩,
  ⟨961, 896, 4, 8, 60⟩,
  ⟨961, 897, 4, 8, 54⟩,
  ⟨961, 960, 4, 8, 54⟩,
  ⟨962, 2, 8, 4, 38⟩,
  ⟨962, 64, 8, 4, 38⟩,
  ⟨962, 66, 8, 6, 60⟩,
  ⟨962, 128, 8, 8, 40⟩,
  ⟨962, 130, 6, 8, 64⟩,
  ⟨962, 192, 6, 8, 64⟩,
  ⟨962, 194, 6, 8, 72⟩,
  ⟨962, 256, 8, 8, 40⟩,
  ⟨962, 258, 6, 8, 64⟩,
  ⟨962, 320, 6, 8, 64⟩,
  ⟨962, 322, 6, 8, 72⟩,
  ⟨962, 384, 6, 8, 58⟩,
  ⟨962, 386, 6, 8, 66⟩,
  ⟨962, 448, 6, 8, 66⟩,
  ⟨962, 450, 6, 8, 62⟩,
  ⟨962, 512, 8, 8, 40⟩,
  ⟨962, 514, 6, 8, 64⟩,
  ⟨962, 576, 6, 8, 64⟩,
  ⟨962, 578, 6, 8, 72⟩,
  ⟨962, 640, 6, 8, 58⟩,
  ⟨962, 642, 6, 8, 66⟩,
  ⟨962, 704, 6, 8, 66⟩,
  ⟨962, 706, 6, 8, 62⟩,
  ⟨962, 768, 6, 8, 58⟩,
  ⟨962, 770, 6, 8, 66⟩,
  ⟨962, 832, 6, 8, 66⟩,
  ⟨962, 834, 6, 8, 62⟩,
  ⟨962, 896, 4, 8, 52⟩,
  ⟨962, 898, 2, 8, 50⟩,
  ⟨962, 960, 2, 8, 50⟩]

theorem erdos1011PriceS10A4L7Range960Keys : erdos1011PriceS10A4L7Range960Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range960Domain 960 3 := by decide +kernel

theorem erdos1011PriceS10A4L7Range960Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range960Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range960 {R J : Nat}
    (hR : 960 ≤ R ∧ R < 963) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range960Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range960Keys erdos1011PriceS10A4L7Range960Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range960
