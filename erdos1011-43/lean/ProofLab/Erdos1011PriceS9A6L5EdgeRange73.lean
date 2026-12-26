import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange73Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange73Table : List Erdos1011PriceWitness := [
  ⟨73, 1, 10, 8, 34⟩,
  ⟨73, 8, 10, 8, 34⟩,
  ⟨73, 9, 10, 10, 44⟩,
  ⟨73, 64, 8, 12, 32⟩,
  ⟨73, 65, 8, 12, 42⟩,
  ⟨73, 72, 8, 12, 42⟩,
  ⟨73, 73, 0, 12, 36⟩,
  ⟨74, 2, 10, 8, 34⟩,
  ⟨74, 8, 10, 8, 34⟩,
  ⟨74, 10, 10, 10, 44⟩,
  ⟨74, 64, 8, 12, 32⟩,
  ⟨74, 66, 8, 12, 42⟩,
  ⟨74, 72, 8, 12, 42⟩,
  ⟨74, 74, 0, 12, 36⟩,
  ⟨75, 1, 10, 8, 42⟩,
  ⟨75, 2, 10, 8, 42⟩,
  ⟨75, 8, 10, 6, 40⟩,
  ⟨75, 9, 10, 8, 62⟩,
  ⟨75, 10, 10, 8, 62⟩,
  ⟨75, 64, 8, 10, 40⟩,
  ⟨75, 65, 8, 10, 58⟩,
  ⟨75, 66, 8, 10, 58⟩,
  ⟨75, 72, 8, 10, 58⟩,
  ⟨75, 73, 8, 10, 62⟩,
  ⟨75, 74, 8, 10, 62⟩,
  ⟨76, 4, 10, 10, 32⟩,
  ⟨76, 8, 10, 10, 32⟩,
  ⟨76, 64, 10, 10, 32⟩,
  ⟨76, 68, 8, 12, 44⟩,
  ⟨76, 72, 8, 12, 44⟩,
  ⟨77, 1, 10, 6, 40⟩,
  ⟨77, 4, 10, 8, 42⟩,
  ⟨77, 5, 10, 8, 62⟩,
  ⟨77, 8, 10, 8, 42⟩,
  ⟨77, 9, 10, 8, 62⟩,
  ⟨77, 64, 8, 10, 40⟩,
  ⟨77, 65, 8, 10, 58⟩,
  ⟨77, 68, 8, 10, 58⟩,
  ⟨77, 69, 8, 10, 62⟩,
  ⟨77, 72, 8, 10, 58⟩,
  ⟨77, 73, 8, 10, 62⟩,
  ⟨78, 2, 10, 8, 40⟩,
  ⟨78, 4, 10, 10, 40⟩,
  ⟨78, 8, 10, 8, 40⟩,
  ⟨78, 10, 8, 10, 60⟩,
  ⟨78, 64, 10, 10, 40⟩,
  ⟨78, 66, 8, 10, 60⟩,
  ⟨78, 68, 8, 10, 60⟩,
  ⟨78, 72, 8, 10, 60⟩,
  ⟨78, 74, 8, 10, 64⟩,
  ⟨79, 1, 8, 6, 46⟩,
  ⟨79, 2, 8, 8, 46⟩,
  ⟨79, 4, 8, 8, 46⟩,
  ⟨79, 5, 8, 8, 72⟩,
  ⟨79, 8, 8, 6, 46⟩,
  ⟨79, 9, 8, 8, 72⟩,
  ⟨79, 10, 8, 8, 72⟩,
  ⟨79, 64, 8, 8, 46⟩,
  ⟨79, 65, 8, 8, 72⟩,
  ⟨79, 66, 8, 10, 72⟩,
  ⟨79, 68, 8, 10, 72⟩,
  ⟨79, 69, 6, 10, 84⟩,
  ⟨79, 72, 8, 8, 72⟩,
  ⟨79, 73, 8, 10, 84⟩,
  ⟨79, 74, 6, 10, 84⟩,
  ⟨80, 16, 10, 10, 26⟩,
  ⟨80, 64, 10, 12, 22⟩,
  ⟨80, 80, 0, 12, 24⟩,
  ⟨81, 1, 10, 10, 32⟩,
  ⟨81, 16, 10, 10, 32⟩,
  ⟨81, 64, 10, 10, 32⟩,
  ⟨81, 65, 8, 12, 44⟩,
  ⟨81, 80, 8, 12, 44⟩,
  ⟨82, 2, 10, 8, 34⟩,
  ⟨82, 16, 10, 8, 34⟩,
  ⟨82, 18, 10, 10, 44⟩,
  ⟨82, 64, 8, 12, 32⟩,
  ⟨82, 66, 8, 12, 42⟩,
  ⟨82, 80, 8, 12, 42⟩,
  ⟨82, 82, 0, 12, 36⟩]

theorem erdos1011PriceS9A6L5EdgeRange73Keys : erdos1011PriceS9A6L5EdgeRange73Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange73Domain 73 10 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange73Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange73Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange73 {R J : Nat}
    (hR : 73 ≤ R ∧ R < 83) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange73Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange73Keys erdos1011PriceS9A6L5EdgeRange73Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange73
