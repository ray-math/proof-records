import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range227Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range227Table : List Erdos1011PriceWitness := [
  ⟨227, 1, 8, 8, 40⟩,
  ⟨227, 2, 8, 8, 40⟩,
  ⟨227, 32, 8, 8, 40⟩,
  ⟨227, 33, 8, 8, 64⟩,
  ⟨227, 34, 8, 8, 64⟩,
  ⟨227, 64, 8, 8, 40⟩,
  ⟨227, 66, 8, 8, 64⟩,
  ⟨227, 128, 8, 8, 40⟩,
  ⟨227, 129, 8, 8, 64⟩,
  ⟨227, 130, 8, 8, 64⟩,
  ⟨227, 160, 8, 8, 64⟩,
  ⟨227, 161, 8, 8, 72⟩,
  ⟨227, 162, 8, 8, 72⟩,
  ⟨227, 192, 8, 8, 64⟩,
  ⟨227, 194, 8, 8, 72⟩,
  ⟨228, 4, 8, 8, 32⟩,
  ⟨228, 32, 8, 8, 32⟩,
  ⟨228, 36, 8, 8, 48⟩,
  ⟨228, 64, 8, 8, 32⟩,
  ⟨228, 68, 8, 8, 48⟩,
  ⟨228, 128, 8, 8, 32⟩,
  ⟨228, 132, 8, 8, 48⟩,
  ⟨228, 160, 8, 8, 48⟩,
  ⟨228, 164, 8, 8, 48⟩,
  ⟨228, 192, 8, 8, 48⟩,
  ⟨228, 196, 8, 8, 48⟩,
  ⟨229, 1, 8, 8, 40⟩,
  ⟨229, 4, 8, 6, 40⟩,
  ⟨229, 5, 8, 8, 64⟩,
  ⟨229, 32, 8, 8, 40⟩,
  ⟨229, 33, 8, 8, 64⟩,
  ⟨229, 36, 8, 8, 64⟩,
  ⟨229, 37, 8, 8, 72⟩,
  ⟨229, 64, 8, 8, 40⟩,
  ⟨229, 68, 8, 8, 64⟩,
  ⟨229, 128, 8, 8, 40⟩,
  ⟨229, 129, 8, 8, 64⟩,
  ⟨229, 132, 8, 8, 64⟩,
  ⟨229, 133, 8, 8, 72⟩,
  ⟨229, 160, 8, 8, 64⟩,
  ⟨229, 161, 8, 8, 72⟩,
  ⟨229, 164, 8, 8, 72⟩,
  ⟨229, 165, 8, 8, 64⟩,
  ⟨229, 192, 8, 8, 64⟩,
  ⟨229, 196, 6, 8, 72⟩,
  ⟨230, 2, 8, 8, 40⟩,
  ⟨230, 4, 8, 8, 40⟩,
  ⟨230, 32, 8, 8, 40⟩,
  ⟨230, 34, 8, 8, 64⟩,
  ⟨230, 36, 8, 8, 64⟩,
  ⟨230, 64, 8, 8, 40⟩,
  ⟨230, 66, 8, 8, 64⟩,
  ⟨230, 68, 8, 8, 64⟩,
  ⟨230, 128, 8, 8, 40⟩,
  ⟨230, 130, 8, 8, 64⟩,
  ⟨230, 132, 8, 8, 64⟩,
  ⟨230, 160, 8, 8, 64⟩,
  ⟨230, 162, 6, 8, 72⟩,
  ⟨230, 164, 6, 8, 68⟩,
  ⟨230, 192, 8, 8, 64⟩,
  ⟨230, 194, 8, 8, 72⟩,
  ⟨230, 196, 6, 8, 72⟩]

theorem erdos1011PriceS10A4L7Range227Keys : erdos1011PriceS10A4L7Range227Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range227Domain 227 4 := by decide +kernel

theorem erdos1011PriceS10A4L7Range227Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range227Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range227 {R J : Nat}
    (hR : 227 ≤ R ∧ R < 231) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range227Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range227Keys erdos1011PriceS10A4L7Range227Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range227
