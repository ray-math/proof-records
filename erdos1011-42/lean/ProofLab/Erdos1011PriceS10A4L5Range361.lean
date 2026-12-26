import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range361Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range361Table : List Erdos1011PriceWitness := [
  ⟨361, 1, 8, 6, 40⟩,
  ⟨361, 8, 8, 6, 40⟩,
  ⟨361, 9, 8, 8, 64⟩,
  ⟨361, 32, 8, 8, 40⟩,
  ⟨361, 33, 8, 8, 64⟩,
  ⟨361, 40, 8, 8, 64⟩,
  ⟨361, 41, 8, 8, 72⟩,
  ⟨361, 64, 8, 8, 40⟩,
  ⟨361, 65, 8, 8, 64⟩,
  ⟨361, 72, 8, 8, 64⟩,
  ⟨361, 73, 8, 8, 72⟩,
  ⟨361, 96, 8, 8, 64⟩,
  ⟨361, 97, 8, 8, 72⟩,
  ⟨361, 104, 8, 8, 72⟩,
  ⟨361, 105, 8, 8, 64⟩,
  ⟨361, 256, 8, 8, 40⟩,
  ⟨361, 257, 8, 8, 64⟩,
  ⟨361, 264, 8, 8, 64⟩,
  ⟨361, 265, 8, 8, 72⟩,
  ⟨361, 288, 8, 8, 64⟩,
  ⟨361, 289, 8, 8, 72⟩,
  ⟨361, 296, 8, 8, 72⟩,
  ⟨361, 297, 8, 8, 64⟩,
  ⟨361, 320, 8, 8, 64⟩,
  ⟨361, 321, 8, 8, 72⟩,
  ⟨361, 328, 8, 8, 72⟩,
  ⟨361, 329, 8, 8, 64⟩,
  ⟨361, 352, 6, 8, 64⟩,
  ⟨361, 353, 4, 8, 58⟩,
  ⟨361, 360, 4, 8, 58⟩,
  ⟨362, 2, 8, 6, 40⟩,
  ⟨362, 8, 8, 6, 40⟩,
  ⟨362, 10, 8, 8, 64⟩,
  ⟨362, 32, 8, 8, 40⟩,
  ⟨362, 34, 8, 8, 64⟩,
  ⟨362, 40, 8, 8, 64⟩,
  ⟨362, 42, 8, 8, 72⟩,
  ⟨362, 64, 8, 8, 40⟩,
  ⟨362, 66, 8, 8, 64⟩,
  ⟨362, 72, 8, 8, 64⟩,
  ⟨362, 74, 8, 8, 72⟩,
  ⟨362, 96, 8, 8, 64⟩,
  ⟨362, 98, 8, 8, 72⟩,
  ⟨362, 104, 8, 8, 72⟩,
  ⟨362, 106, 8, 8, 64⟩,
  ⟨362, 256, 8, 8, 40⟩,
  ⟨362, 258, 8, 8, 64⟩,
  ⟨362, 264, 8, 8, 64⟩,
  ⟨362, 266, 8, 8, 72⟩,
  ⟨362, 288, 8, 8, 64⟩,
  ⟨362, 290, 8, 8, 72⟩,
  ⟨362, 296, 8, 8, 72⟩,
  ⟨362, 298, 8, 8, 64⟩,
  ⟨362, 320, 8, 8, 64⟩,
  ⟨362, 322, 8, 8, 72⟩,
  ⟨362, 328, 8, 8, 72⟩,
  ⟨362, 330, 8, 8, 64⟩,
  ⟨362, 352, 6, 8, 64⟩,
  ⟨362, 354, 4, 8, 58⟩,
  ⟨362, 360, 4, 8, 58⟩]

theorem erdos1011PriceS10A4L5Range361Keys : erdos1011PriceS10A4L5Range361Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range361Domain 361 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range361Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range361Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range361 {R J : Nat}
    (hR : 361 ≤ R ∧ R < 363) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range361Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range361Keys erdos1011PriceS10A4L5Range361Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range361
