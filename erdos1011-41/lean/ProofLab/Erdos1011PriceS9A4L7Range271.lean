import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range271Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range271Table : List Erdos1011PriceWitness := [
  ⟨271, 1, 6, 6, 36⟩,
  ⟨271, 2, 6, 6, 36⟩,
  ⟨271, 4, 6, 6, 36⟩,
  ⟨271, 5, 6, 8, 56⟩,
  ⟨271, 8, 6, 6, 36⟩,
  ⟨271, 9, 6, 6, 56⟩,
  ⟨271, 10, 6, 8, 56⟩,
  ⟨271, 256, 6, 6, 36⟩,
  ⟨271, 257, 6, 8, 56⟩,
  ⟨271, 258, 6, 8, 54⟩,
  ⟨271, 260, 6, 8, 54⟩,
  ⟨271, 261, 6, 8, 62⟩,
  ⟨271, 264, 6, 8, 56⟩,
  ⟨271, 265, 6, 8, 64⟩,
  ⟨271, 266, 6, 8, 62⟩,
  ⟨272, 16, 8, 8, 16⟩,
  ⟨272, 256, 8, 8, 16⟩,
  ⟨272, 272, 0, 8, 16⟩,
  ⟨273, 1, 8, 8, 24⟩,
  ⟨273, 16, 8, 8, 24⟩,
  ⟨273, 17, 8, 8, 32⟩,
  ⟨273, 256, 8, 8, 24⟩,
  ⟨273, 257, 6, 8, 32⟩,
  ⟨273, 272, 6, 8, 32⟩,
  ⟨273, 273, 0, 8, 24⟩,
  ⟨274, 2, 8, 8, 24⟩,
  ⟨274, 16, 8, 8, 24⟩,
  ⟨274, 18, 8, 8, 32⟩,
  ⟨274, 256, 8, 8, 24⟩,
  ⟨274, 258, 6, 8, 32⟩,
  ⟨274, 272, 6, 8, 32⟩,
  ⟨274, 274, 0, 8, 24⟩,
  ⟨275, 1, 8, 8, 32⟩,
  ⟨275, 2, 8, 8, 32⟩,
  ⟨275, 16, 8, 6, 32⟩,
  ⟨275, 17, 8, 8, 48⟩,
  ⟨275, 18, 8, 8, 48⟩,
  ⟨275, 256, 8, 8, 32⟩,
  ⟨275, 257, 6, 8, 46⟩,
  ⟨275, 258, 6, 8, 46⟩,
  ⟨275, 272, 6, 8, 48⟩,
  ⟨275, 273, 6, 8, 46⟩,
  ⟨275, 274, 6, 8, 46⟩,
  ⟨276, 4, 8, 6, 24⟩,
  ⟨276, 16, 8, 6, 24⟩,
  ⟨276, 20, 8, 8, 32⟩,
  ⟨276, 256, 6, 8, 24⟩,
  ⟨276, 260, 6, 8, 30⟩,
  ⟨276, 272, 6, 8, 30⟩,
  ⟨276, 276, 0, 8, 24⟩,
  ⟨277, 1, 8, 6, 32⟩,
  ⟨277, 4, 8, 6, 30⟩,
  ⟨277, 5, 8, 6, 48⟩,
  ⟨277, 16, 8, 6, 32⟩,
  ⟨277, 17, 8, 6, 48⟩,
  ⟨277, 20, 8, 6, 48⟩,
  ⟨277, 21, 8, 8, 48⟩,
  ⟨277, 256, 6, 8, 30⟩,
  ⟨277, 257, 6, 8, 42⟩,
  ⟨277, 260, 6, 8, 44⟩,
  ⟨277, 261, 6, 8, 44⟩,
  ⟨277, 272, 6, 8, 42⟩,
  ⟨277, 273, 4, 8, 40⟩,
  ⟨277, 276, 6, 8, 44⟩,
  ⟨277, 277, 0, 8, 32⟩,
  ⟨278, 2, 8, 8, 32⟩,
  ⟨278, 4, 8, 6, 32⟩,
  ⟨278, 16, 8, 6, 30⟩,
  ⟨278, 18, 8, 8, 48⟩,
  ⟨278, 20, 8, 8, 48⟩,
  ⟨278, 256, 6, 8, 32⟩,
  ⟨278, 258, 6, 8, 42⟩,
  ⟨278, 260, 6, 8, 44⟩,
  ⟨278, 272, 6, 8, 46⟩,
  ⟨278, 274, 6, 8, 44⟩,
  ⟨278, 276, 6, 8, 46⟩]

theorem erdos1011PriceS9A4L7Range271Keys : erdos1011PriceS9A4L7Range271Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range271Domain 271 8 := by decide +kernel

theorem erdos1011PriceS9A4L7Range271Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range271Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range271 {R J : Nat}
    (hR : 271 ≤ R ∧ R < 279) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range271Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range271Keys erdos1011PriceS9A4L7Range271Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range271
