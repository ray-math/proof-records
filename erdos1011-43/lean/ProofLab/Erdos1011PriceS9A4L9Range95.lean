import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range95Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range95Table : List Erdos1011PriceWitness := [
  ⟨95, 1, 6, 4, 36⟩,
  ⟨95, 2, 4, 6, 36⟩,
  ⟨95, 4, 4, 6, 36⟩,
  ⟨95, 5, 4, 6, 54⟩,
  ⟨95, 8, 4, 6, 36⟩,
  ⟨95, 9, 4, 6, 54⟩,
  ⟨95, 10, 4, 6, 54⟩,
  ⟨95, 16, 6, 4, 34⟩,
  ⟨95, 17, 4, 4, 56⟩,
  ⟨95, 18, 4, 6, 54⟩,
  ⟨95, 20, 4, 6, 54⟩,
  ⟨95, 21, 4, 6, 66⟩,
  ⟨95, 64, 6, 2, 34⟩,
  ⟨95, 65, 4, 4, 54⟩,
  ⟨95, 66, 4, 6, 54⟩,
  ⟨95, 68, 4, 6, 54⟩,
  ⟨95, 69, 4, 6, 64⟩,
  ⟨95, 72, 4, 6, 54⟩,
  ⟨95, 73, 4, 6, 64⟩,
  ⟨95, 74, 4, 6, 66⟩,
  ⟨95, 80, 4, 4, 56⟩,
  ⟨95, 81, 4, 6, 66⟩,
  ⟨95, 82, 4, 6, 66⟩,
  ⟨95, 84, 4, 6, 66⟩,
  ⟨95, 85, 4, 6, 72⟩,
  ⟨96, 32, 8, 8, 16⟩,
  ⟨96, 64, 8, 8, 16⟩,
  ⟨97, 1, 8, 6, 24⟩,
  ⟨97, 32, 8, 8, 24⟩,
  ⟨97, 33, 8, 8, 32⟩,
  ⟨97, 64, 8, 8, 24⟩,
  ⟨97, 65, 6, 8, 32⟩,
  ⟨98, 2, 8, 6, 22⟩,
  ⟨98, 32, 6, 8, 24⟩,
  ⟨98, 34, 6, 8, 32⟩,
  ⟨98, 64, 6, 8, 24⟩,
  ⟨98, 66, 6, 8, 32⟩,
  ⟨99, 1, 6, 6, 28⟩,
  ⟨99, 2, 6, 6, 28⟩,
  ⟨99, 32, 6, 6, 28⟩,
  ⟨99, 33, 6, 8, 42⟩,
  ⟨99, 34, 6, 6, 44⟩,
  ⟨99, 64, 6, 6, 28⟩,
  ⟨99, 65, 6, 8, 40⟩,
  ⟨99, 66, 6, 8, 42⟩,
  ⟨100, 4, 8, 6, 24⟩,
  ⟨100, 32, 8, 8, 24⟩,
  ⟨100, 36, 6, 8, 32⟩,
  ⟨100, 64, 8, 8, 24⟩,
  ⟨100, 68, 8, 8, 32⟩,
  ⟨101, 1, 8, 6, 30⟩,
  ⟨101, 4, 8, 6, 30⟩,
  ⟨101, 5, 6, 6, 46⟩,
  ⟨101, 32, 6, 8, 30⟩,
  ⟨101, 33, 6, 8, 44⟩,
  ⟨101, 36, 6, 6, 44⟩,
  ⟨101, 37, 6, 8, 46⟩,
  ⟨101, 64, 6, 8, 30⟩,
  ⟨101, 65, 6, 6, 44⟩,
  ⟨101, 68, 6, 8, 44⟩,
  ⟨101, 69, 6, 8, 46⟩,
  ⟨102, 2, 6, 6, 28⟩,
  ⟨102, 4, 6, 6, 28⟩,
  ⟨102, 32, 6, 6, 28⟩,
  ⟨102, 34, 6, 8, 42⟩,
  ⟨102, 36, 6, 8, 40⟩,
  ⟨102, 64, 6, 6, 28⟩,
  ⟨102, 66, 6, 6, 44⟩,
  ⟨102, 68, 6, 8, 42⟩]

theorem erdos1011PriceS9A4L9Range95Keys : erdos1011PriceS9A4L9Range95Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range95Domain 95 8 := by decide +kernel

theorem erdos1011PriceS9A4L9Range95Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range95Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range95 {R J : Nat}
    (hR : 95 ≤ R ∧ R < 103) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range95Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range95Keys erdos1011PriceS9A4L9Range95Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range95
