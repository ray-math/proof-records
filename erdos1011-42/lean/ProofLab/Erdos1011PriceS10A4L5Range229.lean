import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range229Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range229Table : List Erdos1011PriceWitness := [
  ⟨229, 1, 8, 6, 40⟩,
  ⟨229, 4, 8, 6, 40⟩,
  ⟨229, 5, 8, 8, 64⟩,
  ⟨229, 32, 8, 8, 40⟩,
  ⟨229, 33, 8, 8, 64⟩,
  ⟨229, 36, 8, 8, 64⟩,
  ⟨229, 37, 8, 8, 72⟩,
  ⟨229, 64, 8, 8, 40⟩,
  ⟨229, 65, 8, 8, 64⟩,
  ⟨229, 68, 8, 8, 64⟩,
  ⟨229, 69, 8, 8, 72⟩,
  ⟨229, 96, 8, 8, 64⟩,
  ⟨229, 97, 8, 8, 72⟩,
  ⟨229, 100, 8, 8, 72⟩,
  ⟨229, 101, 8, 8, 64⟩,
  ⟨229, 128, 8, 8, 40⟩,
  ⟨229, 129, 8, 8, 64⟩,
  ⟨229, 132, 8, 8, 64⟩,
  ⟨229, 133, 8, 8, 72⟩,
  ⟨229, 160, 8, 8, 64⟩,
  ⟨229, 161, 8, 8, 72⟩,
  ⟨229, 164, 8, 8, 72⟩,
  ⟨229, 165, 8, 8, 64⟩,
  ⟨229, 192, 8, 8, 64⟩,
  ⟨229, 193, 8, 8, 72⟩,
  ⟨229, 196, 8, 8, 72⟩,
  ⟨229, 197, 8, 8, 64⟩,
  ⟨229, 224, 6, 8, 64⟩,
  ⟨229, 225, 4, 8, 58⟩,
  ⟨229, 228, 4, 8, 58⟩,
  ⟨230, 2, 8, 8, 40⟩,
  ⟨230, 4, 8, 8, 40⟩,
  ⟨230, 32, 8, 8, 40⟩,
  ⟨230, 34, 8, 8, 64⟩,
  ⟨230, 36, 8, 8, 64⟩,
  ⟨230, 64, 8, 8, 40⟩,
  ⟨230, 66, 8, 8, 64⟩,
  ⟨230, 68, 8, 8, 64⟩,
  ⟨230, 96, 8, 8, 64⟩,
  ⟨230, 98, 8, 8, 72⟩,
  ⟨230, 100, 8, 8, 72⟩,
  ⟨230, 128, 8, 8, 40⟩,
  ⟨230, 130, 8, 8, 64⟩,
  ⟨230, 132, 8, 8, 64⟩,
  ⟨230, 160, 8, 8, 64⟩,
  ⟨230, 162, 8, 8, 72⟩,
  ⟨230, 164, 8, 8, 72⟩,
  ⟨230, 192, 8, 8, 64⟩,
  ⟨230, 194, 8, 8, 72⟩,
  ⟨230, 196, 8, 8, 72⟩,
  ⟨230, 224, 6, 8, 68⟩,
  ⟨230, 226, 6, 8, 60⟩,
  ⟨230, 228, 6, 8, 60⟩]

theorem erdos1011PriceS10A4L5Range229Keys : erdos1011PriceS10A4L5Range229Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range229Domain 229 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range229Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range229Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range229 {R J : Nat}
    (hR : 229 ≤ R ∧ R < 231) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range229Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range229Keys erdos1011PriceS10A4L5Range229Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range229
