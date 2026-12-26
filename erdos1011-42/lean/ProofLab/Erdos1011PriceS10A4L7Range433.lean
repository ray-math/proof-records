import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range433Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range433Table : List Erdos1011PriceWitness := [
  ⟨433, 1, 8, 6, 38⟩,
  ⟨433, 16, 8, 8, 40⟩,
  ⟨433, 17, 8, 8, 64⟩,
  ⟨433, 32, 8, 6, 40⟩,
  ⟨433, 33, 8, 8, 64⟩,
  ⟨433, 128, 8, 8, 40⟩,
  ⟨433, 129, 8, 8, 64⟩,
  ⟨433, 144, 6, 8, 64⟩,
  ⟨433, 145, 6, 8, 72⟩,
  ⟨433, 160, 8, 8, 64⟩,
  ⟨433, 161, 8, 8, 72⟩,
  ⟨433, 256, 8, 8, 40⟩,
  ⟨433, 257, 8, 8, 64⟩,
  ⟨433, 272, 6, 8, 64⟩,
  ⟨433, 273, 6, 8, 72⟩,
  ⟨433, 288, 8, 8, 64⟩,
  ⟨433, 289, 8, 8, 72⟩,
  ⟨433, 384, 6, 8, 58⟩,
  ⟨433, 385, 6, 8, 66⟩,
  ⟨433, 400, 6, 8, 62⟩,
  ⟨433, 401, 6, 8, 58⟩,
  ⟨433, 416, 6, 8, 64⟩,
  ⟨433, 417, 6, 8, 60⟩,
  ⟨434, 2, 8, 6, 40⟩,
  ⟨434, 16, 8, 8, 40⟩,
  ⟨434, 18, 8, 8, 64⟩,
  ⟨434, 32, 8, 8, 40⟩,
  ⟨434, 34, 8, 8, 64⟩,
  ⟨434, 128, 8, 8, 40⟩,
  ⟨434, 130, 8, 8, 64⟩,
  ⟨434, 144, 8, 8, 64⟩,
  ⟨434, 146, 6, 8, 72⟩,
  ⟨434, 160, 8, 8, 64⟩,
  ⟨434, 162, 6, 8, 72⟩,
  ⟨434, 256, 8, 8, 40⟩,
  ⟨434, 258, 8, 8, 64⟩,
  ⟨434, 272, 8, 8, 64⟩,
  ⟨434, 274, 6, 8, 72⟩,
  ⟨434, 288, 8, 8, 64⟩,
  ⟨434, 290, 6, 8, 72⟩,
  ⟨434, 384, 6, 8, 62⟩,
  ⟨434, 386, 6, 8, 68⟩,
  ⟨434, 400, 6, 8, 66⟩,
  ⟨434, 402, 6, 8, 60⟩,
  ⟨434, 416, 6, 8, 66⟩,
  ⟨434, 418, 6, 8, 60⟩]

theorem erdos1011PriceS10A4L7Range433Keys : erdos1011PriceS10A4L7Range433Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range433Domain 433 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range433Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range433Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range433 {R J : Nat}
    (hR : 433 ≤ R ∧ R < 435) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range433Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range433Keys erdos1011PriceS10A4L7Range433Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range433
