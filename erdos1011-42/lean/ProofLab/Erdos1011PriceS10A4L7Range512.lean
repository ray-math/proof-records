import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range512Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range512Table : List Erdos1011PriceWitness := [
  ⟨512, 512, 0, 8, 8⟩,
  ⟨513, 1, 8, 8, 16⟩,
  ⟨513, 512, 8, 8, 16⟩,
  ⟨513, 513, 0, 8, 16⟩,
  ⟨514, 2, 8, 8, 16⟩,
  ⟨514, 512, 8, 8, 16⟩,
  ⟨514, 514, 0, 8, 16⟩,
  ⟨515, 1, 8, 8, 24⟩,
  ⟨515, 2, 8, 8, 24⟩,
  ⟨515, 512, 8, 8, 24⟩,
  ⟨515, 513, 8, 8, 32⟩,
  ⟨515, 514, 8, 8, 32⟩,
  ⟨516, 4, 8, 8, 16⟩,
  ⟨516, 512, 8, 8, 16⟩,
  ⟨516, 516, 0, 8, 16⟩,
  ⟨517, 1, 8, 8, 24⟩,
  ⟨517, 4, 8, 8, 24⟩,
  ⟨517, 5, 8, 8, 32⟩,
  ⟨517, 512, 8, 8, 24⟩,
  ⟨517, 513, 8, 8, 32⟩,
  ⟨517, 516, 8, 8, 32⟩,
  ⟨517, 517, 0, 8, 24⟩,
  ⟨518, 2, 8, 8, 24⟩,
  ⟨518, 4, 8, 8, 24⟩,
  ⟨518, 512, 8, 8, 24⟩,
  ⟨518, 514, 8, 8, 32⟩,
  ⟨518, 516, 8, 8, 32⟩,
  ⟨519, 1, 8, 8, 32⟩,
  ⟨519, 2, 8, 8, 32⟩,
  ⟨519, 4, 8, 8, 32⟩,
  ⟨519, 5, 8, 8, 48⟩,
  ⟨519, 512, 8, 8, 32⟩,
  ⟨519, 513, 8, 8, 48⟩,
  ⟨519, 514, 8, 8, 48⟩,
  ⟨519, 516, 8, 8, 48⟩,
  ⟨519, 517, 8, 8, 48⟩,
  ⟨520, 8, 8, 8, 16⟩,
  ⟨520, 512, 8, 8, 16⟩,
  ⟨520, 520, 0, 8, 16⟩,
  ⟨521, 1, 8, 8, 24⟩,
  ⟨521, 8, 8, 8, 24⟩,
  ⟨521, 9, 8, 8, 32⟩,
  ⟨521, 512, 8, 8, 24⟩,
  ⟨521, 513, 8, 8, 32⟩,
  ⟨521, 520, 8, 8, 32⟩,
  ⟨521, 521, 0, 8, 24⟩,
  ⟨522, 2, 8, 8, 24⟩,
  ⟨522, 8, 8, 8, 24⟩,
  ⟨522, 10, 8, 8, 32⟩,
  ⟨522, 512, 8, 8, 24⟩,
  ⟨522, 514, 8, 8, 32⟩,
  ⟨522, 520, 8, 8, 32⟩,
  ⟨522, 522, 0, 8, 24⟩,
  ⟨523, 1, 8, 8, 32⟩,
  ⟨523, 2, 8, 8, 32⟩,
  ⟨523, 8, 8, 8, 32⟩,
  ⟨523, 9, 8, 8, 48⟩,
  ⟨523, 10, 8, 8, 48⟩,
  ⟨523, 512, 8, 8, 32⟩,
  ⟨523, 513, 8, 8, 48⟩,
  ⟨523, 514, 8, 8, 48⟩,
  ⟨523, 520, 8, 8, 48⟩,
  ⟨523, 521, 8, 8, 48⟩,
  ⟨523, 522, 8, 8, 48⟩,
  ⟨524, 4, 8, 8, 24⟩,
  ⟨524, 8, 8, 8, 24⟩,
  ⟨524, 512, 8, 8, 24⟩,
  ⟨524, 516, 8, 8, 32⟩,
  ⟨524, 520, 8, 8, 32⟩,
  ⟨525, 1, 8, 8, 32⟩,
  ⟨525, 4, 8, 8, 32⟩,
  ⟨525, 5, 8, 8, 48⟩,
  ⟨525, 8, 8, 8, 32⟩,
  ⟨525, 9, 8, 8, 48⟩,
  ⟨525, 512, 8, 8, 32⟩,
  ⟨525, 513, 8, 8, 48⟩,
  ⟨525, 516, 8, 8, 48⟩,
  ⟨525, 517, 8, 8, 48⟩,
  ⟨525, 520, 8, 8, 48⟩,
  ⟨525, 521, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L7Range512Keys : erdos1011PriceS10A4L7Range512Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range512Domain 512 14 := by decide +kernel

theorem erdos1011PriceS10A4L7Range512Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range512Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range512 {R J : Nat}
    (hR : 512 ≤ R ∧ R < 526) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range512Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range512Keys erdos1011PriceS10A4L7Range512Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range512
