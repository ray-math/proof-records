import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range238Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range238Table : List Erdos1011PriceWitness := [
  ⟨238, 2, 4, 4, 36⟩,
  ⟨238, 4, 4, 6, 34⟩,
  ⟨238, 8, 6, 4, 34⟩,
  ⟨238, 10, 4, 4, 54⟩,
  ⟨238, 32, 6, 4, 34⟩,
  ⟨238, 34, 4, 4, 54⟩,
  ⟨238, 36, 4, 6, 52⟩,
  ⟨238, 40, 4, 4, 56⟩,
  ⟨238, 42, 4, 6, 66⟩,
  ⟨238, 64, 4, 6, 34⟩,
  ⟨238, 66, 4, 6, 52⟩,
  ⟨238, 68, 4, 6, 52⟩,
  ⟨238, 72, 4, 6, 52⟩,
  ⟨238, 74, 4, 6, 64⟩,
  ⟨238, 128, 4, 4, 36⟩,
  ⟨238, 130, 4, 6, 52⟩,
  ⟨238, 132, 4, 6, 52⟩,
  ⟨238, 136, 4, 4, 54⟩,
  ⟨238, 138, 4, 6, 62⟩,
  ⟨238, 160, 4, 4, 54⟩,
  ⟨238, 162, 4, 6, 62⟩,
  ⟨238, 164, 4, 6, 64⟩,
  ⟨238, 168, 4, 6, 66⟩,
  ⟨238, 170, 4, 6, 70⟩,
  ⟨239, 1, 4, 2, 34⟩,
  ⟨239, 2, 4, 4, 34⟩,
  ⟨239, 4, 4, 4, 34⟩,
  ⟨239, 5, 4, 4, 56⟩,
  ⟨239, 8, 4, 2, 34⟩,
  ⟨239, 9, 4, 4, 54⟩,
  ⟨239, 10, 4, 4, 56⟩,
  ⟨239, 32, 4, 2, 34⟩,
  ⟨239, 33, 4, 4, 54⟩,
  ⟨239, 34, 4, 4, 56⟩,
  ⟨239, 36, 4, 4, 56⟩,
  ⟨239, 37, 3, 6, 68⟩,
  ⟨239, 40, 4, 4, 56⟩,
  ⟨239, 41, 4, 4, 70⟩,
  ⟨239, 42, 3, 6, 70⟩,
  ⟨239, 64, 4, 4, 34⟩,
  ⟨239, 65, 3, 5, 55⟩,
  ⟨239, 66, 3, 6, 53⟩,
  ⟨239, 68, 3, 6, 53⟩,
  ⟨239, 69, 3, 6, 66⟩,
  ⟨239, 72, 3, 5, 55⟩,
  ⟨239, 73, 3, 6, 66⟩,
  ⟨239, 74, 3, 6, 66⟩,
  ⟨239, 128, 4, 2, 34⟩,
  ⟨239, 129, 4, 4, 56⟩,
  ⟨239, 130, 4, 4, 56⟩,
  ⟨239, 132, 4, 4, 56⟩,
  ⟨239, 133, 3, 6, 70⟩,
  ⟨239, 136, 4, 4, 54⟩,
  ⟨239, 137, 4, 4, 70⟩,
  ⟨239, 138, 3, 6, 68⟩,
  ⟨239, 160, 4, 4, 54⟩,
  ⟨239, 161, 4, 4, 70⟩,
  ⟨239, 162, 3, 6, 68⟩,
  ⟨239, 164, 3, 6, 68⟩,
  ⟨239, 165, 3, 6, 77⟩,
  ⟨239, 168, 4, 4, 70⟩,
  ⟨239, 169, 4, 6, 80⟩,
  ⟨239, 170, 3, 6, 77⟩,
  ⟨240, 16, 6, 6, 28⟩,
  ⟨240, 32, 6, 6, 28⟩,
  ⟨240, 64, 6, 6, 28⟩,
  ⟨240, 80, 6, 8, 42⟩,
  ⟨240, 128, 6, 6, 28⟩,
  ⟨240, 144, 6, 6, 42⟩,
  ⟨240, 160, 6, 8, 42⟩]

theorem erdos1011PriceS9A4L9Range238Keys : erdos1011PriceS9A4L9Range238Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range238Domain 238 3 := by decide +kernel

theorem erdos1011PriceS9A4L9Range238Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range238Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range238 {R J : Nat}
    (hR : 238 ≤ R ∧ R < 241) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range238Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range238Keys erdos1011PriceS9A4L9Range238Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range238
