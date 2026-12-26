import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range0Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range0Table : List Erdos1011PriceWitness := [
  ⟨1, 1, 0, 8, 8⟩,
  ⟨2, 2, 0, 8, 8⟩,
  ⟨3, 1, 8, 8, 16⟩,
  ⟨3, 2, 8, 8, 16⟩,
  ⟨4, 4, 0, 8, 8⟩,
  ⟨5, 1, 6, 6, 16⟩,
  ⟨5, 4, 6, 6, 16⟩,
  ⟨5, 5, 0, 8, 16⟩,
  ⟨6, 2, 8, 8, 16⟩,
  ⟨6, 4, 8, 8, 16⟩,
  ⟨7, 1, 8, 6, 24⟩,
  ⟨7, 2, 6, 8, 24⟩,
  ⟨7, 4, 8, 6, 24⟩,
  ⟨7, 5, 8, 8, 32⟩,
  ⟨8, 8, 0, 8, 8⟩,
  ⟨9, 1, 8, 8, 16⟩,
  ⟨9, 8, 8, 8, 16⟩,
  ⟨9, 9, 0, 8, 16⟩,
  ⟨10, 2, 6, 6, 16⟩,
  ⟨10, 8, 6, 6, 16⟩,
  ⟨10, 10, 0, 8, 16⟩,
  ⟨11, 1, 6, 8, 22⟩,
  ⟨11, 2, 8, 6, 24⟩,
  ⟨11, 8, 8, 6, 22⟩,
  ⟨11, 9, 6, 8, 30⟩,
  ⟨11, 10, 8, 8, 32⟩,
  ⟨12, 4, 8, 8, 16⟩,
  ⟨12, 8, 8, 8, 16⟩,
  ⟨13, 1, 8, 6, 22⟩,
  ⟨13, 4, 8, 6, 24⟩,
  ⟨13, 5, 8, 8, 32⟩,
  ⟨13, 8, 6, 8, 22⟩,
  ⟨13, 9, 6, 8, 30⟩,
  ⟨14, 2, 8, 6, 24⟩,
  ⟨14, 4, 6, 8, 24⟩,
  ⟨14, 8, 8, 6, 24⟩,
  ⟨14, 10, 8, 8, 32⟩,
  ⟨15, 1, 6, 6, 28⟩,
  ⟨15, 2, 6, 6, 28⟩,
  ⟨15, 4, 6, 6, 28⟩,
  ⟨15, 5, 6, 8, 42⟩,
  ⟨15, 8, 6, 6, 28⟩,
  ⟨15, 9, 6, 6, 42⟩,
  ⟨15, 10, 6, 8, 42⟩]

theorem erdos1011PriceS9A4L9Range0Keys : erdos1011PriceS9A4L9Range0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range0Domain 0 16 := by decide +kernel

theorem erdos1011PriceS9A4L9Range0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range0Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range0 {R J : Nat}
    (hR : 0 ≤ R ∧ R < 16) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range0Keys erdos1011PriceS9A4L9Range0Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range0
