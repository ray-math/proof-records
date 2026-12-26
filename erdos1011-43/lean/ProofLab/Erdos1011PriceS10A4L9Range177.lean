import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range177Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range177Table : List Erdos1011PriceWitness := [
  ⟨177, 1, 8, 8, 32⟩,
  ⟨177, 16, 8, 8, 32⟩,
  ⟨177, 17, 8, 8, 48⟩,
  ⟨177, 32, 8, 8, 32⟩,
  ⟨177, 33, 8, 8, 48⟩,
  ⟨177, 128, 8, 6, 32⟩,
  ⟨177, 129, 8, 8, 48⟩,
  ⟨177, 144, 8, 8, 48⟩,
  ⟨177, 145, 8, 8, 48⟩,
  ⟨177, 160, 8, 8, 48⟩,
  ⟨177, 161, 8, 8, 48⟩,
  ⟨178, 2, 8, 8, 32⟩,
  ⟨178, 16, 8, 8, 32⟩,
  ⟨178, 18, 8, 8, 48⟩,
  ⟨178, 32, 8, 8, 32⟩,
  ⟨178, 34, 8, 8, 48⟩,
  ⟨178, 128, 8, 8, 32⟩,
  ⟨178, 130, 8, 8, 48⟩,
  ⟨178, 144, 8, 8, 48⟩,
  ⟨178, 146, 8, 8, 48⟩,
  ⟨178, 160, 8, 8, 48⟩,
  ⟨178, 162, 8, 8, 48⟩,
  ⟨179, 1, 8, 8, 40⟩,
  ⟨179, 2, 8, 8, 40⟩,
  ⟨179, 16, 8, 8, 40⟩,
  ⟨179, 17, 6, 8, 64⟩,
  ⟨179, 18, 6, 8, 60⟩,
  ⟨179, 32, 8, 8, 40⟩,
  ⟨179, 33, 8, 8, 64⟩,
  ⟨179, 34, 6, 8, 64⟩,
  ⟨179, 128, 8, 6, 38⟩,
  ⟨179, 129, 8, 8, 64⟩,
  ⟨179, 130, 8, 8, 64⟩,
  ⟨179, 144, 8, 8, 64⟩,
  ⟨179, 145, 6, 8, 72⟩,
  ⟨179, 146, 6, 8, 68⟩,
  ⟨179, 160, 8, 8, 64⟩,
  ⟨179, 161, 8, 8, 72⟩,
  ⟨179, 162, 6, 8, 72⟩,
  ⟨180, 4, 8, 8, 32⟩,
  ⟨180, 16, 8, 8, 32⟩,
  ⟨180, 20, 8, 8, 48⟩,
  ⟨180, 32, 8, 8, 32⟩,
  ⟨180, 36, 8, 8, 48⟩,
  ⟨180, 128, 8, 8, 32⟩,
  ⟨180, 132, 8, 8, 48⟩,
  ⟨180, 144, 8, 8, 48⟩,
  ⟨180, 148, 8, 8, 48⟩,
  ⟨180, 160, 8, 8, 48⟩,
  ⟨180, 164, 8, 8, 48⟩,
  ⟨181, 1, 8, 6, 40⟩,
  ⟨181, 4, 8, 6, 40⟩,
  ⟨181, 5, 8, 8, 64⟩,
  ⟨181, 16, 8, 8, 40⟩,
  ⟨181, 17, 6, 8, 64⟩,
  ⟨181, 20, 6, 8, 64⟩,
  ⟨181, 21, 6, 8, 70⟩,
  ⟨181, 32, 8, 8, 40⟩,
  ⟨181, 33, 6, 8, 64⟩,
  ⟨181, 36, 6, 8, 64⟩,
  ⟨181, 37, 6, 8, 70⟩,
  ⟨181, 128, 8, 6, 40⟩,
  ⟨181, 129, 8, 8, 64⟩,
  ⟨181, 132, 8, 6, 64⟩,
  ⟨181, 133, 8, 8, 72⟩,
  ⟨181, 144, 6, 8, 64⟩,
  ⟨181, 145, 6, 8, 70⟩,
  ⟨181, 148, 6, 8, 70⟩,
  ⟨181, 149, 6, 8, 64⟩,
  ⟨181, 160, 6, 8, 64⟩,
  ⟨181, 161, 6, 8, 70⟩,
  ⟨181, 164, 6, 8, 70⟩,
  ⟨181, 165, 6, 8, 64⟩]

theorem erdos1011PriceS10A4L9Range177Keys : erdos1011PriceS10A4L9Range177Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range177Domain 177 5 := by decide +kernel

theorem erdos1011PriceS10A4L9Range177Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range177Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range177 {R J : Nat}
    (hR : 177 ≤ R ∧ R < 182) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range177Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range177Keys erdos1011PriceS10A4L9Range177Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range177
