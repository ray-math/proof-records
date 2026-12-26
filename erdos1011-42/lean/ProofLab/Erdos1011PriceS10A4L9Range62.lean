import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range62Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range62Table : List Erdos1011PriceWitness := [
  ⟨62, 2, 8, 6, 40⟩,
  ⟨62, 4, 8, 8, 40⟩,
  ⟨62, 8, 8, 8, 40⟩,
  ⟨62, 10, 8, 8, 64⟩,
  ⟨62, 16, 8, 8, 40⟩,
  ⟨62, 18, 8, 8, 64⟩,
  ⟨62, 20, 6, 8, 62⟩,
  ⟨62, 32, 8, 6, 40⟩,
  ⟨62, 34, 8, 8, 64⟩,
  ⟨62, 36, 8, 8, 64⟩,
  ⟨62, 40, 8, 8, 64⟩,
  ⟨62, 42, 6, 8, 72⟩,
  ⟨63, 1, 6, 6, 44⟩,
  ⟨63, 2, 6, 6, 44⟩,
  ⟨63, 4, 6, 6, 44⟩,
  ⟨63, 5, 6, 8, 70⟩,
  ⟨63, 8, 6, 6, 44⟩,
  ⟨63, 9, 6, 8, 70⟩,
  ⟨63, 10, 6, 8, 68⟩,
  ⟨63, 16, 6, 6, 44⟩,
  ⟨63, 17, 6, 8, 70⟩,
  ⟨63, 18, 6, 8, 68⟩,
  ⟨63, 20, 6, 8, 68⟩,
  ⟨63, 21, 6, 8, 82⟩,
  ⟨63, 32, 6, 6, 44⟩,
  ⟨63, 33, 6, 6, 70⟩,
  ⟨63, 34, 6, 8, 70⟩,
  ⟨63, 36, 6, 8, 70⟩,
  ⟨63, 37, 6, 8, 84⟩,
  ⟨63, 40, 6, 8, 70⟩,
  ⟨63, 41, 6, 8, 84⟩,
  ⟨63, 42, 6, 8, 82⟩,
  ⟨64, 64, 0, 8, 8⟩,
  ⟨65, 1, 8, 8, 16⟩,
  ⟨65, 64, 8, 8, 16⟩,
  ⟨65, 65, 0, 8, 16⟩,
  ⟨66, 2, 8, 8, 16⟩,
  ⟨66, 64, 8, 8, 16⟩,
  ⟨66, 66, 0, 8, 16⟩,
  ⟨67, 1, 8, 8, 24⟩,
  ⟨67, 2, 8, 8, 24⟩,
  ⟨67, 64, 8, 8, 24⟩,
  ⟨67, 65, 8, 8, 32⟩,
  ⟨67, 66, 8, 8, 32⟩,
  ⟨68, 4, 8, 8, 16⟩,
  ⟨68, 64, 8, 8, 16⟩,
  ⟨68, 68, 0, 8, 16⟩,
  ⟨69, 1, 8, 8, 24⟩,
  ⟨69, 4, 8, 8, 24⟩,
  ⟨69, 5, 8, 8, 32⟩,
  ⟨69, 64, 8, 8, 24⟩,
  ⟨69, 65, 8, 8, 32⟩,
  ⟨69, 68, 8, 8, 32⟩,
  ⟨69, 69, 0, 8, 24⟩,
  ⟨70, 2, 8, 8, 24⟩,
  ⟨70, 4, 8, 8, 24⟩,
  ⟨70, 64, 8, 8, 24⟩,
  ⟨70, 66, 8, 8, 32⟩,
  ⟨70, 68, 8, 8, 32⟩,
  ⟨71, 1, 8, 8, 32⟩,
  ⟨71, 2, 8, 8, 32⟩,
  ⟨71, 4, 8, 8, 32⟩,
  ⟨71, 5, 8, 8, 48⟩,
  ⟨71, 64, 8, 8, 32⟩,
  ⟨71, 65, 8, 8, 48⟩,
  ⟨71, 66, 8, 8, 48⟩,
  ⟨71, 68, 8, 8, 48⟩,
  ⟨71, 69, 8, 8, 48⟩,
  ⟨72, 8, 8, 8, 16⟩,
  ⟨72, 64, 8, 8, 16⟩,
  ⟨72, 72, 0, 8, 16⟩,
  ⟨73, 1, 8, 8, 24⟩,
  ⟨73, 8, 8, 8, 24⟩,
  ⟨73, 9, 8, 8, 32⟩,
  ⟨73, 64, 8, 8, 24⟩,
  ⟨73, 65, 8, 8, 32⟩,
  ⟨73, 72, 8, 8, 32⟩,
  ⟨73, 73, 0, 8, 24⟩]

theorem erdos1011PriceS10A4L9Range62Keys : erdos1011PriceS10A4L9Range62Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range62Domain 62 12 := by decide +kernel

theorem erdos1011PriceS10A4L9Range62Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range62Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range62 {R J : Nat}
    (hR : 62 ≤ R ∧ R < 74) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range62Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range62Keys erdos1011PriceS10A4L9Range62Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range62
