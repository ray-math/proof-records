import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange73Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange73Table : List Erdos1011PriceWitness := [
  ⟨73, 1, 10, 10, 64⟩,
  ⟨73, 8, 10, 10, 64⟩,
  ⟨73, 9, 10, 12, 74⟩,
  ⟨73, 64, 10, 14, 38⟩,
  ⟨73, 65, 10, 14, 50⟩,
  ⟨73, 72, 10, 14, 50⟩,
  ⟨73, 73, 0, 14, 42⟩,
  ⟨74, 2, 10, 10, 64⟩,
  ⟨74, 8, 10, 10, 64⟩,
  ⟨74, 10, 10, 12, 74⟩,
  ⟨74, 64, 10, 14, 38⟩,
  ⟨74, 66, 10, 14, 50⟩,
  ⟨74, 72, 10, 14, 50⟩,
  ⟨74, 74, 0, 14, 42⟩,
  ⟨75, 1, 10, 10, 60⟩,
  ⟨75, 2, 10, 10, 60⟩,
  ⟨75, 8, 10, 8, 60⟩,
  ⟨75, 9, 10, 10, 82⟩,
  ⟨75, 10, 10, 10, 82⟩,
  ⟨75, 64, 10, 12, 48⟩,
  ⟨75, 65, 10, 12, 70⟩,
  ⟨75, 66, 10, 12, 70⟩,
  ⟨75, 72, 10, 12, 70⟩,
  ⟨75, 73, 10, 12, 74⟩,
  ⟨75, 74, 10, 12, 74⟩,
  ⟨76, 4, 10, 12, 54⟩,
  ⟨76, 8, 10, 12, 54⟩,
  ⟨76, 64, 10, 12, 42⟩,
  ⟨76, 68, 10, 14, 52⟩,
  ⟨76, 72, 10, 14, 52⟩,
  ⟨77, 1, 10, 8, 60⟩,
  ⟨77, 4, 10, 10, 60⟩,
  ⟨77, 5, 10, 10, 82⟩,
  ⟨77, 8, 10, 10, 60⟩,
  ⟨77, 9, 10, 10, 82⟩,
  ⟨77, 64, 10, 12, 48⟩,
  ⟨77, 65, 10, 12, 70⟩,
  ⟨77, 68, 10, 12, 70⟩,
  ⟨77, 69, 10, 12, 74⟩,
  ⟨77, 72, 10, 12, 70⟩,
  ⟨77, 73, 10, 12, 74⟩,
  ⟨78, 2, 10, 10, 52⟩,
  ⟨78, 4, 10, 12, 50⟩,
  ⟨78, 8, 10, 10, 52⟩,
  ⟨78, 10, 10, 12, 72⟩,
  ⟨78, 64, 10, 12, 50⟩,
  ⟨78, 66, 10, 12, 72⟩,
  ⟨78, 68, 10, 12, 72⟩,
  ⟨78, 72, 10, 12, 72⟩,
  ⟨78, 74, 10, 12, 76⟩,
  ⟨79, 1, 10, 8, 56⟩,
  ⟨79, 2, 10, 10, 56⟩,
  ⟨79, 4, 10, 10, 56⟩,
  ⟨79, 5, 10, 10, 88⟩,
  ⟨79, 8, 10, 8, 56⟩,
  ⟨79, 9, 10, 10, 88⟩,
  ⟨79, 10, 10, 10, 88⟩,
  ⟨79, 64, 10, 10, 56⟩,
  ⟨79, 65, 10, 10, 88⟩,
  ⟨79, 66, 10, 12, 88⟩,
  ⟨79, 68, 10, 12, 88⟩,
  ⟨79, 69, 10, 12, 102⟩,
  ⟨79, 72, 10, 10, 88⟩,
  ⟨79, 73, 10, 12, 102⟩,
  ⟨79, 74, 10, 12, 102⟩,
  ⟨80, 16, 10, 12, 66⟩,
  ⟨80, 64, 10, 14, 28⟩,
  ⟨80, 80, 0, 14, 28⟩,
  ⟨81, 1, 10, 12, 54⟩,
  ⟨81, 16, 10, 12, 54⟩,
  ⟨81, 64, 10, 12, 42⟩,
  ⟨81, 65, 10, 14, 52⟩,
  ⟨81, 80, 10, 14, 52⟩,
  ⟨82, 2, 10, 10, 64⟩,
  ⟨82, 16, 10, 10, 64⟩,
  ⟨82, 18, 10, 12, 74⟩,
  ⟨82, 64, 10, 14, 38⟩,
  ⟨82, 66, 10, 14, 50⟩,
  ⟨82, 80, 10, 14, 50⟩,
  ⟨82, 82, 0, 14, 42⟩]

theorem erdos1011PriceS10A7L5EdgeRange73Keys : erdos1011PriceS10A7L5EdgeRange73Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange73Domain 73 10 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange73Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange73Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange73 {R J : Nat}
    (hR : 73 ≤ R ∧ R < 83) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange73Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange73Keys erdos1011PriceS10A7L5EdgeRange73Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange73
