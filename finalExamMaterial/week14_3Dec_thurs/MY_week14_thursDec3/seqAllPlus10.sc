// #Sireum #Logika

//∀ ∃

import org.sireum._

//add 10 to all elements
def allPlus10(nums: ZS): Unit = {
  //function contract?
  Contract(
    Modifies(nums), 
    Ensures(
      All(0 until nums.size) (k => nums(k) == In(nums)(k) + 10)
    )
  )

  var i: Z = 0
  while (i < nums.size) {
    //loop invariant block?
    Invariant(
      Modifies(i, nums), 
      //bound the loop counter 
      i >= 0, 
      i <= nums.size,
      //say the size of the sequence doesn't change 
      nums.size == In(nums).size,
      //say what has changed in the sequence 
      All(0 until i) (k => (nums(k) == (In(nums)(k) + 10))),
      //DO HAVE TO SAY WHAT IS UNCHANGED since we are relying on initial values
      All(i until nums.size) (k => (nums(k) == In(nums)(k)))
    )

    nums(i) = nums(i) + 10
    i = i + 1
  }
}

///////////////////////////

var test: ZS = ZS(4,1,3,8,10,2)

allPlus10(test)

//what do we want to assert?
assert(test == ZS(14, 11, 13, 18, 20, 12))