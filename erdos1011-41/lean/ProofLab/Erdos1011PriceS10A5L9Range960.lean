import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range960Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range960Table : List Erdos1011PriceWitness := [
  ⟨960, 64, 8, 6, 32⟩,
  ⟨960, 128, 8, 8, 32⟩,
  ⟨960, 256, 8, 6, 32⟩,
  ⟨960, 320, 8, 8, 48⟩,
  ⟨960, 512, 8, 8, 32⟩,
  ⟨960, 576, 8, 8, 50⟩,
  ⟨960, 640, 6, 10, 48⟩,
  ⟨960, 768, 8, 8, 50⟩,
  ⟨960, 832, 8, 10, 54⟩,
  ⟨961, 1, 6, 6, 36⟩,
  ⟨961, 64, 6, 6, 36⟩,
  ⟨961, 65, 6, 6, 56⟩,
  ⟨961, 128, 6, 6, 36⟩,
  ⟨961, 129, 6, 8, 56⟩,
  ⟨961, 256, 6, 6, 36⟩,
  ⟨961, 320, 6, 8, 56⟩,
  ⟨961, 512, 6, 6, 36⟩,
  ⟨961, 513, 6, 8, 56⟩,
  ⟨961, 576, 6, 8, 56⟩,
  ⟨961, 577, 6, 8, 66⟩,
  ⟨961, 640, 6, 8, 56⟩,
  ⟨961, 641, 6, 10, 68⟩,
  ⟨961, 768, 6, 8, 56⟩,
  ⟨961, 832, 6, 10, 68⟩,
  ⟨962, 2, 8, 4, 38⟩,
  ⟨962, 64, 8, 6, 40⟩,
  ⟨962, 66, 6, 6, 62⟩,
  ⟨962, 128, 6, 8, 40⟩,
  ⟨962, 130, 6, 8, 60⟩,
  ⟨962, 256, 8, 6, 38⟩,
  ⟨962, 258, 8, 6, 62⟩,
  ⟨962, 320, 6, 6, 64⟩,
  ⟨962, 322, 6, 8, 72⟩,
  ⟨962, 512, 6, 8, 40⟩,
  ⟨962, 514, 6, 8, 60⟩,
  ⟨962, 576, 6, 8, 60⟩,
  ⟨962, 578, 6, 8, 68⟩,
  ⟨962, 640, 6, 10, 58⟩,
  ⟨962, 642, 6, 10, 68⟩,
  ⟨962, 768, 6, 8, 60⟩,
  ⟨962, 770, 6, 8, 70⟩,
  ⟨962, 832, 6, 8, 70⟩,
  ⟨962, 834, 6, 10, 70⟩,
  ⟨963, 1, 6, 6, 36⟩,
  ⟨963, 2, 6, 4, 36⟩,
  ⟨963, 64, 6, 4, 36⟩,
  ⟨963, 65, 6, 6, 62⟩,
  ⟨963, 66, 6, 6, 60⟩,
  ⟨963, 128, 6, 6, 36⟩,
  ⟨963, 129, 4, 8, 64⟩,
  ⟨963, 130, 6, 6, 62⟩,
  ⟨963, 256, 6, 6, 36⟩,
  ⟨963, 258, 6, 6, 62⟩,
  ⟨963, 320, 6, 6, 62⟩,
  ⟨963, 322, 4, 8, 78⟩,
  ⟨963, 512, 6, 6, 36⟩,
  ⟨963, 513, 4, 8, 64⟩,
  ⟨963, 514, 6, 6, 62⟩,
  ⟨963, 576, 6, 6, 62⟩,
  ⟨963, 577, 4, 8, 76⟩,
  ⟨963, 578, 4, 8, 78⟩,
  ⟨963, 640, 4, 8, 64⟩,
  ⟨963, 641, 4, 8, 76⟩,
  ⟨963, 642, 4, 8, 76⟩,
  ⟨963, 768, 4, 8, 64⟩,
  ⟨963, 770, 4, 8, 76⟩,
  ⟨963, 832, 4, 8, 76⟩,
  ⟨963, 834, 4, 8, 84⟩]

theorem erdos1011PriceS10A5L9Range960Keys : erdos1011PriceS10A5L9Range960Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range960Domain 960 4 := by decide +kernel

theorem erdos1011PriceS10A5L9Range960Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range960Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range960 {R J : Nat}
    (hR : 960 ≤ R ∧ R < 964) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range960Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range960Keys erdos1011PriceS10A5L9Range960Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range960
